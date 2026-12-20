//! Host prover for the M0 prototype, round 2 (narrow AIR). Usage: pool-prover <t128|t256> [ztests]
//! Writes ../out/<target>/{proof.postcard, proof.fixed, public.bin, stats.txt, proof_tamper_*.postcard}.
use std::fs;
use std::io::Read;
use std::time::Instant;

use p3_air::BaseAir;
use p3_air::symbolic::AirLayout;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_poseidon2_air::RoundConstants;
use p3_uni_stark::{OpeningShape, StarkSecurityParams, prove, verify_with_log_quotient_chunks};
use pool_stmt::air::{DEPTH, PoolAir, Witness};
use rand::rngs::StdRng;
use rand::{Rng, RngExt, SeedableRng};

fn os_seed() -> [u8; 32] {
    let mut s = [0u8; 32];
    fs::File::open("/dev/urandom").unwrap().read_exact(&mut s).unwrap();
    s
}

macro_rules! run {
    ($m:ident, $modbits:expr, $sr:literal, $ztests:expr) => {{
        use pool_stmt::$m::*;
        type Ll = LL;
        let frame_bytes = pool_stmt::wire::T128_FRI37_FRAME_BYTES + if stringify!($m) == "t128s10" { 1344 } else { 0 };
        let out_dir = std::env::var("M0_OUT").unwrap_or(format!("{}/../../out/{}", env!("CARGO_MANIFEST_DIR"), stringify!($m)));
        fs::create_dir_all(&out_dir).unwrap();
        let air = air();
        // exploration knobs (host only); the on-chain program uses the constants
        let log_arity: usize = std::env::var("M0_LOG_ARITY").map(|v| v.parse().unwrap()).unwrap_or(LOG_ARITY);
        let log_final: usize = std::env::var("M0_LOG_FINAL").map(|v| v.parse().unwrap()).unwrap_or(LOG_FINAL);
        let num_queries: usize = std::env::var("M0_NUM_QUERIES").map(|v| v.parse().unwrap()).unwrap_or(NUM_QUERIES);
        let lay = AirLayout { main_width: air.width(), num_public_values: air.num_public_values(),
            num_periodic_columns: air.num_periodic_columns(), ..Default::default() };
        let trace_dom = TwoAdicMultiplicativeCoset::new(Val::ONE, HEIGHT.trailing_zeros() as usize).unwrap();

        // --- the narrow AIR's permutation must equal Plonky3's Poseidon2Air (round 1 layout) ---
        let (b, p, e) = round_constants();
        let mut rng = StdRng::from_seed(os_seed());
        let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random::<Val>()) };
        let (x, y, z) = (rnd(), rnd(), rnd());
        if WIDTH > 2 * DIGEST {
            let wide_a = PoolAir::<Val, Ll, WIDTH, SBOX_DEGREE, $sr, HALF_FULL, PARTIAL, DIGEST>::new(
                Box::new(RoundConstants::new(b, p, e)), 128);
            assert_eq!(air.pre_commit(x,y,z),wide_a.leaf(x,y,z));
            for lvl in [0,7,DEPTH-1] { assert_eq!(air.node(lvl,x,y),wide_a.node(lvl,x,y)); }
        } else {
            // Independent stock permutation reference for the two-absorption compression.
            let constants=RoundConstants::new(b,p,e);
            let perm = |input| {
                let m=p3_poseidon2_air::generate_trace_rows::<Val,Ll,WIDTH,SBOX_DEGREE,$sr,HALF_FULL,PARTIAL>(vec![input],&constants,0);
                let off=m.values.len()-WIDTH;
                core::array::from_fn::<_,WIDTH,_>(|i|m.values[off+i])
            };
            for lvl in [0,7,DEPTH-1] {
                let mut input=[Val::ZERO;WIDTH]; input[..DIGEST].copy_from_slice(&x); input[DIGEST]=Val::from_u64(16+lvl as u64);
                let mut mid=perm(input); for i in 0..DIGEST {mid[i]+=y[i];}
                let out=perm(mid); let expected: [Val;DIGEST]=core::array::from_fn(|i|out[i]+y[i]);
                assert_eq!(air.node(lvl,x,y),expected,"secure sponge != stock Poseidon2 reference");
            }
        }
        println!("compression cross-check: native AIR == stock Poseidon2 reference");

        let pub_sign: u8 = std::env::var("M0_PUB_SIGN").map(|v| v.parse().unwrap()).unwrap_or(0);
        let pub_amount: u64 = std::env::var("M0_PUB_AMOUNT").map(|v| v.parse().unwrap()).unwrap_or(500_000_000);
        let v_in: u64 = std::env::var("M0_V_IN").map(|v| v.parse().unwrap()).unwrap_or(if pub_sign == 0 { 1_000_000_000 } else { 500_000_000 });
        let v_out: u64 = if pub_sign == 0 { v_in.checked_sub(pub_amount).unwrap() } else { v_in.checked_add(pub_amount).unwrap() };
        let make_witness = |index: u32, rng: &mut StdRng| {
            let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random::<Val>()) };
            let (sk, nk, r, pre_out) = (rnd(), rnd(), rnd(), rnd());
            // Build a real NoteTree when using KoalaBear width-24 (D == 9); fallback for T256 research only.
            let (real_index, siblings) = if DIGEST == pool_stmt::notetree::DIGEST_ELEMS && stringify!($m).starts_with("t128") {
                let mut tree = pool_stmt::notetree::NoteTree::new();
                let leaf_vals = air.leaf(sk, nk, r, v_in);
                let mut leaf_bytes = [0u8; 36];
                for i in 0..9 {
                    leaf_bytes[4 * i..4 * i + 4].copy_from_slice(&(leaf_vals[i].as_canonical_u64() as u32).to_le_bytes());
                }
                let prefix = (index & 7) as usize;
                for _ in 0..prefix {
                    let dec = rnd();
                    let mut db = [0u8; 36];
                    for i in 0..9 {
                        db[4 * i..4 * i + 4].copy_from_slice(&(dec[i].as_canonical_u64() as u32).to_le_bytes());
                    }
                    tree.append_bytes(&db).unwrap();
                }
                let li = tree.append_bytes(&leaf_bytes).unwrap();
                let (sibs_kb, _) = tree.proof(li).unwrap();
                let sibs: [[Val; DIGEST]; DEPTH] = core::array::from_fn(|lvl| {
                    core::array::from_fn(|i| Val::from_u64(sibs_kb[lvl][i].as_canonical_u64()))
                });
                (li, sibs)
            } else {
                (index, core::array::from_fn(|_| rnd()))
            };
            Witness { sk, nk, r, v_in, v_out, pre_out, index: real_index, siblings }
        };
        let root_of = |w: &Witness<Val, DIGEST>| {
            let mut cur = air.leaf(w.sk, w.nk, w.r, w.v_in);
            for lvl in 0..DEPTH {
                cur = if (w.index >> lvl) & 1 == 1 { air.node(lvl, w.siblings[lvl], cur) } else { air.node(lvl, cur, w.siblings[lvl]) };
            }
            cur
        };
        let digest_of = |pis: &[Val]| pool_stmt::statement_digest(&pis.iter().map(|v| v.as_canonical_u64()).collect::<Vec<_>>());
        let prove_with = |w: &Witness<Val, DIGEST>, recipient: &[u8; 32], os: &[u8; 32], digest_override: Option<[u8; 32]>| {
            let (trace, pis) = air.generate(w, recipient, 1, pub_amount, pub_sign);
            let d = digest_override.unwrap_or_else(|| digest_of(&pis));
            let bind = pool_stmt::witness_blinding(&w.sk, &w.nk, &w.r, w.v_in, w.index, &w.siblings);
            let config = prover_config_with_queries(os, &d, &bind, log_arity, log_final, num_queries);
            let t = Instant::now();
            let proof: ProverProof = prove(&config, &air, trace, &pis).expect("prove");
            (proof, pis, t.elapsed().as_secs_f64())
        };

        let index: u32 = rng.random::<u32>() & ((1 << DEPTH) - 1);
        let w = make_witness(index, &mut rng);
        let recipient: [u8; 32] = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11)); // stand-in vault PDA
        let t0 = Instant::now();
        let (_, pis0) = air.generate(&w, &recipient, 1, pub_amount, pub_sign);
        let t_trace = t0.elapsed().as_secs_f64();
        assert_eq!(&pis0[..DIGEST], &root_of(&w)[..], "root mismatch");
        let os = os_seed();
        let (proof, pis, t_prove) = prove_with(&w, &recipient, &os, None);
        let bytes = postcard::to_allocvec(&proof).unwrap();
        let fixed = bincode::serialize(&proof).unwrap();

        // --- verifier side: RNG-free config, proof decoded from bytes into the verifier's type ---
        let vconfig = verifier_config_with_queries(log_arity, log_final, num_queries);
        let vproof: Proof = postcard::from_bytes(&bytes).unwrap();
        let lqc = p3_uni_stark::get_log_num_quotient_chunks_for_domain::<Val, _>(&air, lay, trace_dom, 1);
        assert_eq!(lqc, LOG_QUOTIENT_CHUNKS, "stmt LOG_QUOTIENT_CHUNKS constant is stale");
        let t2 = Instant::now();
        verify_with_log_quotient_chunks(&vconfig, &air, &vproof, &pis, lqc).expect("verify");
        let t_verify = t2.elapsed().as_secs_f64();
        assert!(verify_with_log_quotient_chunks(&vconfig, &air, &vproof, &pis, lqc + 1).is_err(), "wrong chunk constant must fail");
        let mut bad = pis.clone();
        bad[2 * DIGEST] += Val::ONE;
        let rec_rejected = verify_with_log_quotient_chunks(&vconfig, &air, &vproof, &bad, lqc).is_err();
        let mut bad_nf = pis.clone();
        bad_nf[DIGEST] += Val::ONE;
        let nf_rejected = verify_with_log_quotient_chunks(&vconfig, &air, &vproof, &bad_nf, lqc).is_err();

        // --- Z4 (P3): the verifier RNG cannot produce randomness ---
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        let z4 = std::panic::catch_unwind(|| pool_stmt::VerifierRng::from_seed([]).next_u32()).is_err();
        std::panic::set_hook(prev);
        assert!(z4, "Z4: VerifierRng produced a value");

        // --- security and hiding budget ---
        let fri = fri_params_with_queries(ChallengeMmcsOf::<pool_stmt::VerifierRng>::new(ValMmcsOf::<pool_stmt::VerifierRng>::new(
            pool_stmt::FieldHash::new(pool_stmt::SolSha256), pool_stmt::Compress::new(pool_stmt::SolSha256), 0,
            pool_stmt::VerifierRng)), log_arity, log_final, num_queries);
        let sec = |coll: usize| StarkSecurityParams::from_air::<Val, Challenge, _>(
            fri.security_regime(), &air, AirLayout::from_air::<Val>(&air), trace_dom,
            $modbits, coll, 2, OpeningShape::hiding(EXT_DEGREE), fri.grinding_sites());
        let proven = proof.proven_security(&sec(128));
        let pi = proof.proven_security(&sec(1024));
        let conj = proof.conjectured_security(&sec(1024));
        let budget = 2 * (NUM_QUERIES + EXT_DEGREE * 2);

        let ov = &proof.opened_values;
        let ood_elems = ov.trace_local.len() + ov.trace_next.as_ref().map_or(0, |v| v.len())
            + ov.quotient_chunks.iter().map(|c| c.len()).sum::<usize>() + ov.random.as_ref().map_or(0, |v| v.len());
        let ip = &proof.opening_proof.1.input_openings;
        let leaf_bytes: usize = ip.iter().map(|b| postcard::to_allocvec(&b.opened_values).unwrap().len()).sum();
        let ip_bytes = postcard::to_allocvec(ip).unwrap().len();
        let cp_bytes = postcard::to_allocvec(&proof.opening_proof.1.commit_phase_openings).unwrap().len();
        println!("SHAPE input trees: {}", ip.len());
        for (i, b) in ip.iter().enumerate() {
            println!("SHAPE input {i}: rows {:?}, salts {:?}, sibling hashes {}", b.opened_values[0].iter().map(|v| v.len()).collect::<Vec<_>>(), b.opening_proof.0[0].iter().map(|v| v.len()).collect::<Vec<_>>(), b.opening_proof.1.sibling_hashes.len());
        }
        for (i, b) in proof.opening_proof.1.commit_phase_openings.iter().enumerate() {
            println!("SHAPE FRI {i}: siblings/query {}, salts {:?}, sibling hashes {}", b.sibling_values[0].len(), b.opening_proof.0[0].iter().map(|v| v.len()).collect::<Vec<_>>(), b.opening_proof.1.sibling_hashes.len());
        }
        let mut max_compact = bytes.len();
        let mut height = proof.degree_bits + LOG_BLOWUP;
        let max_input = pool_stmt::wire::max_siblings(height, num_queries);
        for b in ip {
            let hashes = &b.opening_proof.1.sibling_hashes;
            let max = vec![[0u8; 32]; max_input];
            max_compact += postcard::to_allocvec(&max).unwrap().len() - postcard::to_allocvec(hashes).unwrap().len();
        }
        for b in &proof.opening_proof.1.commit_phase_openings {
            height -= (b.sibling_values[0].len() + 1).trailing_zeros() as usize;
            let hashes = &b.opening_proof.1.sibling_hashes;
            let max = vec![[0u8; 32]; pool_stmt::wire::max_siblings(height, num_queries)];
            max_compact += postcard::to_allocvec(&max).unwrap().len() - postcard::to_allocvec(hashes).unwrap().len();
        }
        println!("SHAPE maximum compact payload {max_compact}; invariant frame {}", max_compact+4);
        if (stringify!($m) == "t128" || stringify!($m) == "t128s10") && log_arity == 3 && log_final == 7 && num_queries == 28 {
            assert_eq!(max_compact+4, frame_bytes);
            let frame = pool_stmt::wire::encode(&bytes, frame_bytes).unwrap();
            assert_eq!(pool_stmt::wire::decode(&frame, frame.len()).unwrap(), bytes);
            fs::write(format!("{out_dir}/proof.frame"), frame).unwrap();
        }
        let fp_bytes = postcard::to_allocvec(&proof.opening_proof.1.final_poly).unwrap().len();
        let ov_bytes = postcard::to_allocvec(&proof.opened_values).unwrap().len();
        let hid_bytes = postcard::to_allocvec(&proof.opening_proof.0).unwrap().len();
        let mut stats = format!(
"target {} (round 2, narrow AIR)\ntrace {} rows x {} cols ({} periodic columns), public values {}\nfri: log_blowup {} queries {} max_log_arity {} log_final_poly_len {} rounds {}\n\
degree_bits {} log quotient chunks {} (quotient chunks opened {})\nproof bytes (postcard) {}\nproof bytes (fixed-width, bincode 1 fixint) {}\n  opened values at zeta/g*zeta: {} B ({} ext elements)\n  input openings (rows+salts+multiproofs): {} B, of which opened rows+salts {} B\n  commit-phase openings: {} B\n  final poly: {} B\n  hidden random-column openings at zeta: {} B\n\
prove time {:.3} s (trace gen {:.3} s), host verify {:.4} s\n\
proven security (p3-security, collision 128): unique-decoding {} bits, list-decoding {} bits\n\
IOP-only (collision cap lifted): proven unique-decoding {} bits, list-decoding {} bits; conjectured {} bits\n\
hiding budget 2(s + d*k) = {} vs random values per column {} (margin {:.1}x)\n\
negative controls (host): wrong recipient rejected {}, wrong nullifier rejected {}\nZ4 VerifierRng panics on draw: {}\n",
            stringify!($m), HEIGHT, air.width(), air.num_periodic_columns(), pis.len(), LOG_BLOWUP, NUM_QUERIES, log_arity, log_final,
            proof.opening_proof.1.commit_phase_commits.len(), proof.degree_bits, lqc, ov.quotient_chunks.len(), bytes.len(), fixed.len(),
            ov_bytes, ood_elems, ip_bytes, leaf_bytes, cp_bytes, fp_bytes, hid_bytes,
            t_prove, t_trace, t_verify,
            proven.unique_decoding_bits, proven.list_decoding_bits,
            pi.unique_decoding_bits, pi.list_decoding_bits, conj.security_bits,
            budget, HEIGHT, HEIGHT as f64 / budget as f64, rec_rejected, nf_rejected, z4);

        fs::write(format!("{out_dir}/proof.postcard"), &bytes).unwrap();
        fs::write(format!("{out_dir}/proof.fixed"), &fixed).unwrap();
        let pv: Vec<u8> = pis.iter().flat_map(|x| x.as_canonical_u64().to_le_bytes()).collect();
        fs::write(format!("{out_dir}/public.bin"), pv).unwrap();
        // tampered proofs for the on-chain negative control (K9); each must still parse and fail on the host
        let mut tc = bytes.clone();
        tc[10] ^= 1; // inside the trace commitment root (1-byte cap length, then 32 raw bytes)
        let pc: Proof = postcard::from_bytes(&tc).expect("commit-tampered proof parses");
        let mut po: Proof = postcard::from_bytes(&bytes).unwrap();
        po.opened_values.trace_local[0] += Challenge::ONE;
        let to = postcard::to_allocvec(&po).unwrap();
        let tamper = (verify_with_log_quotient_chunks(&vconfig, &air, &pc, &pis, lqc).is_err(),
            verify_with_log_quotient_chunks(&vconfig, &air, &po, &pis, lqc).is_err());
        stats += &format!("host tamper controls: commitment byte rejected {}, OOD value rejected {}\n", tamper.0, tamper.1);
        assert!(tamper.0 && tamper.1);
        fs::write(format!("{out_dir}/proof_tamper_commit.postcard"), &tc).unwrap();
        fs::write(format!("{out_dir}/proof_tamper_ood.postcard"), &to).unwrap();

        fs::write(format!("{out_dir}/stats.txt"), &stats).unwrap(); // checkpoint before extra proofs
        drop(vproof); drop(pc); drop(po); // do not retain copies across Z5/Z7
        if stringify!($m) == "t128s10" && std::env::args().nth(2).as_deref() == Some("stream") {
            let vp: pool_stmt::t128s10::Proof = postcard::from_bytes(&bytes).unwrap();
            let pv: Vec<pool_stmt::t128s10::Val> = postcard::from_bytes(&postcard::to_allocvec(&pis).unwrap()).unwrap();
            let (setup, queries) = pool_stmt::streaming::prepare_with_queries(&vp, &pv, num_queries).unwrap();
            let sb = postcard::to_allocvec(&setup).unwrap();
            println!("STREAM setup {} bytes", sb.len());
            fs::write(format!("{out_dir}/stream-setup.bin"),pool_stmt::wire::encode(&sb,pool_stmt::streaming::SETUP_FRAME_BYTES).unwrap()).unwrap();
            for (q, query) in queries.iter().enumerate() {
                let qb=postcard::to_allocvec(query).unwrap();
                println!("STREAM query {q} {} bytes, host accepted",qb.len());
                fs::write(format!("{out_dir}/query-{q:02}.bin"),qb).unwrap();
            }
        }
        if $ztests {
            // Z5 (P2): (a) same os_rand + statement + witness -> identical bytes; (b) another recipient -> new commitments;
            // mutant: drop the statement digest (constant digest) -> commitments shared, which (b) must catch.
            let (pa, _, _) = prove_with(&w, &recipient, &os, None);
            let z5a = postcard::to_allocvec(&pa).unwrap() == bytes;
            let mut rec2 = recipient;
            rec2[0] ^= 1;
            let (pb, _, _) = prove_with(&w, &rec2, &os, None);
            let z5b = pb.commitments.trace != proof.commitments.trace;
            let (m1, _, _) = prove_with(&w, &recipient, &os, Some([0u8; 32]));
            let (m2, _, _) = prove_with(&w, &rec2, &os, Some([0u8; 32]));
            let mutant_caught = m1.commitments.trace == m2.commitments.trace;
            stats += &format!("Z5 (a) same os_rand + statement -> identical proof bytes: {}\nZ5 (b) different recipient -> different trace root: {}\n\
Z5 mutation (digest dropped) -> trace root shared, so (b) would fail: {}\n", z5a, z5b, mutant_caught);
            // Z7 (P5): shape across witnesses
            let mut lens = Vec::new();
            drop(pa); drop(pb); drop(m1); drop(m2);
            let count = std::env::var("M0_Z7_COUNT").map(|v| v.parse::<usize>().unwrap()).unwrap_or(5);
            let indices = [0u32, (1 << DEPTH) - 1, 0xAAAAA, 0x55555];
            let mut frame_lens = Vec::new();
            let mut stream_schedules = Vec::new();
            fs::write(format!("{out_dir}/z7-progress.csv"),"case,compact_bytes,bincode_bytes,invariant_frame_bytes,stream_checks\n").unwrap();
            for j in 0..count {
                if j % 5 == 0 { println!("Z7 progress {j}/{count}"); }
                let idx = indices.get(j).copied().unwrap_or_else(|| rng.random::<u32>() & ((1 << DEPTH) - 1));
                let wi = make_witness(idx, &mut rng);
                let (pz, _, _) = prove_with(&wi, &recipient, &os_seed(), None);
                let sib_total: usize = pz.opening_proof.1.input_openings.iter()
                    .map(|b| postcard::to_allocvec(&b.opening_proof).unwrap().len()).sum();
                if (stringify!($m) == "t128" || stringify!($m) == "t128s10") && log_arity == 3 && log_final == 7 {
                    let payload = postcard::to_allocvec(&pz).unwrap();
                    let frame = pool_stmt::wire::encode(&payload, frame_bytes).unwrap();
                    let decoded: Proof = postcard::from_bytes(pool_stmt::wire::decode(&frame, frame.len()).unwrap()).unwrap();
                    let (_, pv) = air.generate(&wi, &recipient, 1, pub_amount, pub_sign);
                    verify_with_log_quotient_chunks(&vconfig, &air, &decoded, &pv, lqc).unwrap();
                    frame_lens.push(frame.chunks(pool_stmt::wire::UPLOAD_BYTES).map(|c| c.len()).collect::<Vec<_>>());
                    if stringify!($m)=="t128s10" {
                        let vp:pool_stmt::t128s10::Proof=postcard::from_bytes(&payload).unwrap();
                        let pis:Vec<pool_stmt::t128s10::Val>=postcard::from_bytes(&postcard::to_allocvec(&pv).unwrap()).unwrap();
                        let (setup,queries)=pool_stmt::streaming::prepare(&vp,&pis).unwrap();
                        let setup_bytes=postcard::to_allocvec(&setup).unwrap();
                        let setup_frame=pool_stmt::wire::encode(&setup_bytes,pool_stmt::streaming::SETUP_FRAME_BYTES).unwrap();
                        let mut schedule=setup_frame.chunks(pool_stmt::wire::UPLOAD_BYTES).map(|b|b.len()+3).collect::<Vec<_>>();
                        for query in queries {
                            let qb=postcard::to_allocvec(&query).unwrap();
                            assert_eq!(qb.len(),4893);
                            schedule.extend(qb.chunks(pool_stmt::wire::UPLOAD_BYTES).map(|b|b.len()+3));
                        }
                        stream_schedules.push(schedule);
                    }
                }
                lens.push((idx, postcard::to_allocvec(&pz).unwrap().len(), bincode::serialize(&pz).unwrap().len(), sib_total));
                use std::io::Write;
                let last=lens.last().unwrap();
                writeln!(fs::OpenOptions::new().create(true).append(true).open(format!("{out_dir}/z7-progress.csv")).unwrap(),"{j},{},{},{},{}",last.1,last.2,frame_bytes,stream_schedules.len()).unwrap();
            }
            if !frame_lens.is_empty() {
                assert!(frame_lens.iter().all(|v| v == &frame_lens[0]));
                stats += &format!("Z7 invariant frames: {} proofs, {} bytes, {} chunks, final {} bytes; all decoded proofs verified\n", frame_lens.len(), frame_bytes, frame_lens[0].len(), frame_lens[0].last().unwrap());
            }
            if !stream_schedules.is_empty() {
                assert!(stream_schedules.iter().all(|v|v==&stream_schedules[0]));
                stats += &format!("Z7 streaming: {} witnesses, 4 setup uploads + 56 query fragments; identical instruction sizes including 3-byte headers; {} instruction bytes total\n",stream_schedules.len(),stream_schedules[0].iter().sum::<usize>());
            }
            stats += "Z7 shape (case number, postcard B, fixed-width B, pruned multiproof postcard B; witness index withheld):\n";
            for (case, (_, a, b, c)) in lens.iter().enumerate() {
                stats += &format!("  {} {} {} {}\n", case, a, b, c);
            }
        }
        print!("{stats}");
        fs::write(format!("{out_dir}/stats.txt"), &stats).unwrap();
    }};
}

fn main() {
    let target = std::env::args().nth(1).unwrap_or("t128".into());
    let z = std::env::args().nth(2).as_deref() == Some("ztests");
    match target.as_str() {
        "t128" => run!(t128, 248, 0, z),
        "t256" => run!(t256, 320, 1, z),
        "t128s10" => run!(t128s10, 248, 0, z),
        "t256b10" => run!(t256b10, 320, 1, z),
        "t128s8" => run!(t128s8, 248, 0, z),
        "t128d8" => run!(t128d8, 248, 0, z),
        "t128b8" => run!(t128b8, 248, 0, z),
        "t128b9" => run!(t128b9, 248, 0, z),
        _ => panic!("target"),
    }
}
