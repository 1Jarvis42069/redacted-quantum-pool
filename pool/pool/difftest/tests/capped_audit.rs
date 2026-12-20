//! Host-level tests for the capped query split (A-D4):
//! 1. 5 cap seals + bottom queries accept exactly what the full path accepts.
//! 2. Every byte of a bottom query and every sealed cap node is load-bearing.
//! 3. Final-polynomial comparison (V4) is reached and enforced on the capped path.
use pool_difftest::*;
use pool_stmt::{packed, streaming::{self, CAP_DEPTH}};

fn load_or_gen(nq: usize) -> Case {
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("out/q{nq}"));
    load_case(&dir, 0, nq).unwrap_or_else(|| {
        let c = gen_case(nq, 0xD1FF_0000 + (nq as u64) * 1000);
        save_case(&dir, 0, &c);
        c
    })
}

fn run(nq: usize) {
    let c = load_or_gen(nq);
    let (setup, full) = streaming::prepare_with_queries(&c.proof(), &c.pis, nq).expect("prepare");
    for (q, f) in full.iter().enumerate() { setup.verify_query(q, f).expect("full path honest"); }
    let mut caps = vec![[[0u8; 32]; 5]; nq];
    for t in 0..5 {
        let w = setup.cap_proof(t, CAP_DEPTH, &full).expect("cap proof");
        let nodes = setup.seal_cap(t, CAP_DEPTH, &w).expect("seal");
        for q in 0..nq { caps[q][t] = nodes[q]; }
        // every hash of the seal wire is load-bearing; length is exact
        for i in 0..w.len() { let mut b = w.clone(); b[i][7] ^= 1; assert!(setup.seal_cap(t, CAP_DEPTH, &b).is_err(), "seal flip {t}/{i}"); }
        assert!(setup.seal_cap(t, CAP_DEPTH, &w[..w.len() - 1]).is_err(), "seal short {t}");
        let mut long = w.clone(); long.push([0; 32]); assert!(setup.seal_cap(t, CAP_DEPTH, &long).is_err(), "seal long {t}");
        assert!(setup.seal_cap((t + 1) % 5, CAP_DEPTH, &w).is_err(), "seal wrong tree {t}");
    }
    let (mut flips, mut accepted) = (0usize, Vec::new());
    for q in 0..nq {
        let b = setup.bottom_query(CAP_DEPTH, &full[q]);
        setup.verify_query_capped(q, &b, CAP_DEPTH, &caps[q]).expect("capped honest");
        // a full query is not a bottom query and the reverse
        assert!(setup.verify_query_capped(q, &full[q], CAP_DEPTH, &caps[q]).is_err(), "full accepted as capped {q}");
        assert!(setup.verify_query(q, &b).is_err(), "bottom accepted as full {q}");
        // wrong position / wrong sealed node
        assert!(setup.verify_query_capped((q + 1) % nq, &b, CAP_DEPTH, &caps[(q + 1) % nq]).is_err() || packed::encode(&full[q]) == packed::encode(&full[(q + 1) % nq]), "wrong index {q}");
        for t in 0..5 { let mut bad = caps[q]; bad[t][0] ^= 1; assert!(setup.verify_query_capped(q, &b, CAP_DEPTH, &bad).is_err(), "sealed node {q}/{t} not checked"); }
        if q % 7 != 0 { continue; }
        let wire = packed::encode(&b);
        for off in 0..wire.len() {
            let mut w = wire.clone(); w[off] ^= 1; flips += 1;
            let ok = packed::decode(&w).ok().is_some_and(|x| setup.verify_query_capped(q, &x, CAP_DEPTH, &caps[q]).is_ok());
            if ok { accepted.push((q, off)); }
        }
    }
    println!("CAPPED q{nq}: {flips} single-bit wire flips, accepted {}: {:?}", accepted.len(), &accepted[..accepted.len().min(12)]);
    assert!(accepted.is_empty(), "a tampered bottom query was accepted");
}

#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct PointM { point: Challenge, values: Vec<Challenge> }
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct MatrixM { shift: Val, log_height: usize, points: Vec<PointM> }
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct ClaimM { root: Cap, matrices: Vec<MatrixM> }
#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct SetupM { version: u32, claims: Vec<ClaimM>, alpha: Challenge, betas: Vec<Challenge>, indices: Vec<usize>, commits: Vec<Cap>, final_poly: Vec<Challenge> }

/// Reach V4 (`folded != final_poly(x)`) on the capped path while all Merkle and cap checks pass.
fn run_final_poly(nq: usize) {
    let c = load_or_gen(nq);
    let (setup, full) = streaming::prepare_with_queries(&c.proof(), &c.pis, nq).expect("prepare");
    let mut caps = vec![[[0u8; 32]; 5]; nq];
    for t in 0..5 {
        let w = setup.cap_proof(t, CAP_DEPTH, &full).expect("cap proof");
        let nodes = setup.seal_cap(t, CAP_DEPTH, &w).expect("seal");
        for q in 0..nq { caps[q][t] = nodes[q]; }
    }
    let base: SetupM = postcard::from_bytes(&postcard::to_allocvec(&setup).unwrap()).unwrap();
    let rt: streaming::Setup = postcard::from_bytes(&postcard::to_allocvec(&base).unwrap()).unwrap();
    let b0 = setup.bottom_query(CAP_DEPTH, &full[0]);
    rt.verify_query_capped(0, &b0, CAP_DEPTH, &caps[0]).expect("honest mirror capped");
    for (idx, basis) in [(0usize, 0usize), (127, 1)] {
        let mut forged = base.clone();
        bump_ext(&mut forged.final_poly[idx], basis);
        let s: streaming::Setup = postcard::from_bytes(&postcard::to_allocvec(&forged).unwrap()).unwrap();
        assert!(s.verify_query_capped(0, &b0, CAP_DEPTH, &caps[0]).is_err(), "forged final_poly[{idx}] accepted on capped path (q{nq})");
    }
}

#[test] fn capped_equivalence_t192() { silence_panics(); run(42) }
#[test] fn capped_equivalence_t128() { silence_panics(); run(28) }
#[test] fn capped_final_poly_compare_t192() { silence_panics(); run_final_poly(42) }
#[test] fn capped_final_poly_compare_t128() { silence_panics(); run_final_poly(28) }
