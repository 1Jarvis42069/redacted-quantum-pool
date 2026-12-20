//! TEST-ONLY. Pins k (number of batched openings in the PCS batching combination) for the shipped
//! T128 (28 queries) and T192 (42 queries) configs, and the proven security terms that follow from it.
//! CI fails if k grows past the margin that keeps every proven IOP term at or above the suite's name.
//!
//! Three independent derivations of k must agree:
//!  (a) counting the (column, opening point) pairs the verifier actually batches, from a real proof's opened
//!      values plus the hiding PCS's extra openings (the layout setup.rs prepare_stage4 + streaming.rs sample_first build);
//!  (b) the 395-field packed query layout (row widths 16, 51, 8x16) times the points each matrix is opened at;
//!  (c) Plonky3's own `StarkSecurityParams::from_air` (uni-stark security.rs `num_batched_openings`) on the production AIR.
use p3_air::BaseAir;
use p3_field::{PrimeCharacteristicRing, PrimeField64, coset::TwoAdicMultiplicativeCoset};
use p3_security::fri::FriRegime;
use p3_security::stark::proven_security_report;
use p3_security::{GrindingSites, InstanceShape, Regime, SecurityReport};
use p3_uni_stark::{OpeningShape, StarkSecurityParams};
use pool_difftest::*;

/// floor(log2 |KoalaBear^8|); log2(p^8) = 247.92, floored as the library's integer field-bit input.
fn modulus_bits() -> usize { (8.0 * (Val::ORDER_U64 as f64).log2()).floor() as usize }

fn k_from_proof(p: &Proof) -> usize {
    let ov = &p.opened_values; let hid = &p.opening_proof.0;
    assert_eq!(hid.len(), 3, "hidden openings: random, trace, quotient");
    let random = ov.random.as_ref().unwrap().len() + hid[0][0][0].len();
    let trace = ov.trace_local.len() + hid[1][0][0].len() + ov.trace_next.as_ref().unwrap().len() + hid[1][0][1].len();
    let quotient: usize = ov.quotient_chunks.iter().zip(&hid[2]).map(|(q, h)| q.len() + h[0].len()).sum();
    random + trace + quotient
}

fn params(nq: usize, collision: usize) -> StarkSecurityParams {
    let a = air();
    let fri = FriRegime { log_blowup: LOG_BLOWUP, num_queries: nq, log_final_poly_len: LOG_FINAL, max_log_arity: LOG_ARITY,
        commit_pow_bits: 0, query_pow_bits: 0 };
    StarkSecurityParams::from_air::<Val, Challenge, _>(fri, &a, p3_air::AirLayout::from_air(&a),
        TwoAdicMultiplicativeCoset::new(Val::ONE, 11).unwrap(), modulus_bits(), collision, 2,
        OpeningShape::hiding(EXT_DEGREE), GrindingSites::NONE)
}
fn report(p: &StarkSecurityParams, nq: usize, k: usize, degree_bits: usize, collision: usize) -> SecurityReport {
    let regime = FriRegime { log_blowup: LOG_BLOWUP, num_queries: nq, log_final_poly_len: LOG_FINAL, max_log_arity: LOG_ARITY,
        commit_pow_bits: 0, query_pow_bits: 0 };
    let air = p3_security::StarkAirParams { num_constraints: p.num_constraints, max_constraint_degree: p.air_max_constraint_degree,
        num_quotient_chunks: p.num_quotient_chunks, max_combo: p.max_combo };
    let shape = InstanceShape { log_trace_length: degree_bits, modulus_bits: modulus_bits(), collision_resistance: collision, num_batched_functions: k };
    proven_security_report(&regime, &air, &shape, &[], &GrindingSites::NONE)
}
fn ldr(r: &SecurityReport) -> (usize, f64, Vec<(String, f64)>) {
    let l = r.ldr.as_ref().expect("list-decoding regime");
    let m = match l.regime { Regime::ListDecoding { m } => m, _ => unreachable!() };
    (m, l.security_bits(), l.terms().iter().map(|t| (format!("{}{}", t.label, t.component.map(|c| format!("/{c}")).unwrap_or_default()), t.bits.bits())).collect())
}

/// Independent recomputation of the batching term (not via the library): DKT26 Thm 5.12 exceptional-line count
/// C = 8 n (m+1/2)^3 / (3 rho_minus), rho_minus = (2^d - 1)/n, and bits = log2|F| - log2 C - log2(k-1).
fn batching_bits_dkt26(k: usize, m: usize, degree_bits: usize) -> f64 {
    let n = 2f64.powi((degree_bits + LOG_BLOWUP) as i32);
    let rho_minus = (2f64.powi(degree_bits as i32) - 1.0) / n;
    let c = 8.0 * n * (m as f64 + 0.5).powi(3) / (3.0 * rho_minus);
    modulus_bits() as f64 - c.log2() - ((k - 1) as f64).log2()
}
/// The formula in reviewer's council note (reviewer.md:62): log2|F| - log2(2 (m+1/2)^5 n rho^-3/2 / 3) - log2(k-1), m = 3.
fn batching_bits_fable(k: usize) -> f64 {
    247.91 - (2.0 * 3.5f64.powi(5) * 2f64.powi(22) * 2f64.powi(15) / 3.0).log2() - ((k - 1) as f64).log2()
}

/// BCI+20 Thm 1.5 (Johnson, oldest reviewed bound): (k-1) (m+1/2)^7 n^2 / (3 rho^{3/2} |F|), m = 3. Reference only.
fn batching_bits_bci20(k: usize) -> f64 {
    247.91 - (3.5f64.powi(7) * 2f64.powi(44) * 2f64.powi(15) / 3.0).log2() - ((k - 1) as f64).log2()
}

#[test]
fn batched_openings_k_and_security() {
    silence_panics();
    for (nq, target) in [(28usize, 128.0f64), (42, 192.0)] {
        let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("out/q{nq}"));
        let c = load_case(&dir, 0, nq).unwrap_or_else(|| gen_case(nq, 0x5ec0_0000 + nq as u64));
        let p = c.proof();
        // (a) from the proof the verifier batches
        let ka = k_from_proof(&p);
        // (b) packed layout: random 16 @ zeta, trace 51 @ zeta and zeta*g, 8 quotient chunks x 16 @ zeta
        let kb = 16 + 2 * 51 + 8 * 16;
        // (c) Plonky3 library derivation on the production AIR
        let pl = params(nq, 256);
        let kc = pl.num_batched_functions;
        let a = air();
        println!("SECURITY q{nq}: AIR width {} main_next {} | constraints {} max_degree {} quotient_chunks {} | k: proof {ka} packed {kb} library {kc}",
            BaseAir::<Val>::width(&a), !BaseAir::<Val>::main_next_row_columns(&a).is_empty(), pl.num_constraints, pl.air_max_constraint_degree, pl.num_quotient_chunks);
        assert_eq!((ka, kb), (kc, kc), "k derivations disagree");
        assert_eq!(kc, 246, "k changed: re-run the margin analysis in REPORT-REVIEWER-VERIFIER.md");
        assert_eq!(pl.num_quotient_chunks, 1 << (LOG_QUOTIENT_CHUNKS + 1), "library chunk count != the verifier's fixed 8");
        assert_eq!(p.degree_bits, 12);
        for collision in [256usize, 128] {
            let r = report(&pl, nq, kc, p.degree_bits, collision);
            let (m, bits, terms) = ldr(&r);
            println!("  collision cap {collision}: proven LDR m={m} -> {bits:.2} bits; UDR {:.2} bits", r.udr.security_bits());
            for (l, b) in &terms { println!("    {l:<28} {b:.2}"); }
            if collision == 256 {
                let batch = terms.iter().find(|t| t.0.contains("batch")).map(|t| t.1).expect("batching term");
                let mine = batching_bits_dkt26(kc, m, p.degree_bits);
                println!("  batching: library {batch:.3}, my DKT26 recomputation {mine:.3}, reviewer reviewer.md:62 formula {:.3}", batching_bits_fable(kc));
                assert!((batch - mine).abs() < 0.01, "batching term formula drifted");
                println!("  batching BCI+20 (m=3, reference only): {:.3}", batching_bits_bci20(kc));
                // Conservative guard independent of DKT26 (2026, recent): the BCHKS25 form must also clear the target,
                // which holds while k - 1 <= 2^(202.46 - target) (= 1409 for T192).
                assert!(batching_bits_fable(kc) >= target, "BCHKS25-form batching below {target}");
                println!("  BCHKS25-form margin: k-1 <= {:.0}", 2f64.powf(202.46 - target).floor());
                // Same bound with the exact log2|F| = 8 log2(p) = 247.9095 instead of the rounded 202.46 constant:
                // eps = (k-1) * 2 (m+1/2)^5 n / (3 rho^{3/2} |F|), m = 3, n = 2^22, rho = 2^-10.
                let exact_const = 8.0 * (Val::ORDER_U64 as f64).log2() - (2.0 * 3.5f64.powi(5) * 2f64.powi(22) * 2f64.powi(15) / 3.0).log2();
                let kmax = 2f64.powf(exact_const - target).floor().min(1e15) as usize; // T128: 2^74, capped for printing
                let bits = exact_const - ((kc - 1) as f64).log2();
                println!("  BCHKS25-form exact: const {exact_const:.4}, k = {kc}, term {bits:.3} bits, margin k-1 <= {kmax}{}", if kmax >= 1_000_000_000_000_000 { " (capped; true 2^74.5)" } else { "" });
                assert!(kc - 1 <= kmax, "q{nq}: k = {kc} past the BCHKS25-form margin k-1 <= {kmax}");
                if nq == 42 { assert_eq!(kmax, 1406, "T192 BCHKS25 margin moved: re-derive"); assert!(bits >= 194.5, "T192 batching term {bits:.3}"); }
                assert!(bits >= target, "q{nq}: proven IOP bits {bits:.2} below suite target {target}");
                // margin: largest k that keeps the proven composite >= target (binary search through the library)
                let (mut lo, mut hi) = (kc, 1usize << 40);
                while hi - lo > 1 { let mid = (lo + hi) / 2; if ldr(&report(&pl, nq, mid, 12, 256)).1 >= target { lo = mid } else { hi = mid } }
                println!("  margin: composite stays >= {target} up to k = {lo} (now {kc}; {:.1}x headroom)", lo as f64 / kc as f64);
                assert!(kc <= lo);
            }
        }
    }
}
