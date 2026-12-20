//! Generate deterministic real-NoteTree streaming proof bundles for the no-fixture E2E lifecycle:
//!   1. `a-exit`         (T192, q=42): User A deposits 1.0 SOL (idx 0), User B deposits 0.8 SOL (idx 1);
//!                                     User A exits 0.5 SOL, keeps 0.5 SOL change note `c_a_change` (idx 2).
//!   2. `a-spend-change` (T192, q=42): User A spends `c_a_change` (idx 2) against live root after [C_A, C_B, C_A_change],
//!                                     exits 0.3 SOL, keeps 0.2 SOL change `c_a_change2` (idx 3).
//!   3. `t192-topup`     (T192, q=42): User B spends C_B (idx 1, 0.8 SOL) against live root after [C_A, C_B, C_A_change, C_A_change2],
//!                                     tops up +0.2 SOL -> 1.0 SOL note `c_b_topup` (idx 4).
//!   4. `private-xfer`   (T192, q=42): User A spends `c_a_change2` (idx 3, 0.2 SOL); P3a fee-only: pub_amount=fee, recipient=float PDA
//!                                     (pure private transfer -> `c_xfer` at idx 5, zero SOL moved).
//!   5. `t128-exit`      (T128, q=28): Standalone real-tree T128 exit (1 deposit `[C_128]` -> 0.5 SOL exit).

use std::fs;
use std::time::Instant;

use p3_field::PrimeField64;
use p3_uni_stark::prove;
use pool_stmt::air::Witness;
use pool_stmt::notetree::{NoteTree, encode_digest};
use pool_stmt::t128s10::*;
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

fn gen_note(seed: u8) -> ([Val; DIGEST], [Val; DIGEST], [Val; DIGEST]) {
    let mut rng = StdRng::from_seed([seed; 32]);
    let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random::<Val>()) };
    (rnd(), rnd(), rnd())
}

fn prove_and_export(
    name: &str,
    out_dir: &str,
    w: &Witness<Val, DIGEST>,
    recipient: &[u8; 32],
    pub_amount: u64,
    pub_sign: u8,
    num_queries: usize,
    os_seed_byte: u8,
) -> ([u8; 36], [u8; 36]) {
    let t0 = Instant::now();
    let a = air();
    let (trace, pis) = a.generate(w, recipient, 1, pub_amount, pub_sign);
    let pis_u64: Vec<u64> = pis.iter().map(|v| v.as_canonical_u64()).collect();
    let d = pool_stmt::statement_digest(&pis_u64);
    let bind = pool_stmt::witness_blinding(&w.sk, &w.nk, &w.r, w.v_in, w.index, &w.siblings);
    let config = prover_config_with_queries(&[os_seed_byte; 32], &d, &bind, LOG_ARITY, LOG_FINAL, num_queries);
    let proof: ProverProof = prove(&config, &a, trace, &pis).expect("prove");
    let proof_bytes = postcard::to_allocvec(&proof).unwrap();
    let mut vproof: Proof = postcard::from_bytes(&proof_bytes).unwrap();

    let (setup, queries) = pool_stmt::streaming::prepare_with_queries(&vproof, &pis, num_queries).unwrap();
    let sb = postcard::to_allocvec(&setup).unwrap();
    let stream_setup_bin = pool_stmt::wire::encode(&sb, pool_stmt::streaming::SETUP_FRAME_BYTES).unwrap();

    let cache_bytes = if num_queries == 42 {
        pool_stmt::streaming::CACHE_BYTES_T192
    } else {
        pool_stmt::streaming::CACHE_BYTES_T128
    };
    let mut cache_buf = vec![0u8; cache_bytes];
    let mut cache = pool_stmt::streaming::Frontier::new(&mut cache_buf).unwrap();
    let cached_dir = format!("{out_dir}/cached");
    let packed_dir = format!("{out_dir}/full-packed");
    // Freeze 2 P1a: unpruned queries for the full-path op 23 (no cache).
    let full_dir = format!("{out_dir}/full");
    fs::create_dir_all(&full_dir).unwrap();
    fs::create_dir_all(&cached_dir).unwrap();
    fs::create_dir_all(&packed_dir).unwrap();

    let mut packed_total = 0usize;
    for (q, full) in queries.iter().enumerate() {
        fs::write(format!("{full_dir}/query-{q:02}.bin"), pool_stmt::packed::encode(full)).unwrap();
        let wire = setup.prune_query(q, full, &cache);
        let packed = pool_stmt::packed::encode(&wire);
        setup.verify_cached_for(q, num_queries, wire, &mut cache).unwrap();
        packed_total += packed.len();
        fs::write(format!("{packed_dir}/query-{q:02}.bin"), packed).unwrap();
    }

    // Freeze 2 P1b: capped wire (ops 25 + 24). cap/tree-t.bin = the op-25 proof for tree t; capped/query-qq.bin =
    // each path cut to height - CAP_DEPTH siblings, checked here against the sealed nodes.
    {
        let d = pool_stmt::streaming::CAP_DEPTH;
        fs::create_dir_all(format!("{out_dir}/cap")).unwrap();
        fs::create_dir_all(format!("{out_dir}/capped")).unwrap();
        let mut caps = vec![[[0u8; 32]; 5]; num_queries];
        for t in 0..5 {
            let w = setup.cap_proof(t, d, &queries).unwrap();
            let nodes = setup.seal_cap(t, d, &w).unwrap();
            for q in 0..num_queries { caps[q][t] = nodes[q]; }
            fs::write(format!("{out_dir}/cap/tree-{t}.bin"), w.concat()).unwrap();
        }
        for (q, full) in queries.iter().enumerate() {
            let b = setup.bottom_query(d, full);
            setup.verify_query_capped(q, &b, d, &caps[q]).unwrap();
            fs::write(format!("{out_dir}/capped/query-{q:02}.bin"), pool_stmt::packed::encode(&b)).unwrap();
        }
    }
    vproof.opening_proof.1.input_openings.clear();
    vproof.opening_proof.1.commit_phase_openings.clear();
    let input = pool_stmt::setup::Input { proof: vproof, public: pis.clone() };
    let setup_input_bin = pool_stmt::binwire::encode_input(&input).unwrap();
    fs::write(format!("{cached_dir}/setup-input.bin"), &setup_input_bin).unwrap();
    fs::write(format!("{packed_dir}/stream-setup.bin"), &stream_setup_bin).unwrap();

    let root_bytes = encode_digest(&core::array::from_fn(|i| pis[i]));
    let cout_bytes = encode_digest(&core::array::from_fn(|i| pis[35 + i]));
    println!(
        "[{name}] q={num_queries} sign={pub_sign} amt={pub_amount} setup_in={} B packed={} B total={} B time={:.2}s",
        setup_input_bin.len(),
        packed_total,
        setup_input_bin.len() + packed_total,
        t0.elapsed().as_secs_f64()
    );
    (root_bytes, cout_bytes)
}

fn main() {
    let base = std::env::var("OUT_BASE")
        .unwrap_or_else(|_| format!("{}/../../out/notetree-e2e", env!("CARGO_MANIFEST_DIR")));
    fs::create_dir_all(&base).unwrap();
    let a = air();

    // Shared real NoteTree starting EMPTY!
    let mut tree = NoteTree::new();

    // User A deposit (1.0 SOL, index 0)
    let (sk_a, nk_a, r_a) = gen_note(0xA1);
    let c_a = a.leaf(sk_a, nk_a, r_a, 1_000_000_000);
    let idx_a = tree.append(c_a).unwrap();
    assert_eq!(idx_a, 0);

    // User B deposit (0.8 SOL, index 1)
    let (sk_b, nk_b, r_b) = gen_note(0xB1);
    let c_b = a.leaf(sk_b, nk_b, r_b, 800_000_000);
    let idx_b = tree.append(c_b).unwrap();
    assert_eq!(idx_b, 1);

    // 1. User A partial exit (0.5 SOL out, 0.5 SOL change note with known secrets sk_a2, nk_a2, r_a2)
    let (sk_a2, nk_a2, r_a2) = gen_note(0xA2);
    let pre_a2 = a.pre_commit(sk_a2, nk_a2, r_a2);
    let (sibs_a, root_after_ab) = tree.proof(idx_a).unwrap();
    let recip_a: [u8; 32] = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));
    let w_a_exit = Witness {
        sk: sk_a, nk: nk_a, r: r_a,
        v_in: 1_000_000_000, v_out: 500_000_000, pre_out: pre_a2,
        index: idx_a, siblings: sibs_a,
    };
    let (r1, c_a_change) = prove_and_export(
        "a-exit", &format!("{base}/a-exit"), &w_a_exit, &recip_a, 500_000_000, 0, 42, 0x31,
    );
    assert_eq!(r1, encode_digest(&root_after_ab));
    assert_eq!(c_a_change, encode_digest(&a.leaf(sk_a2, nk_a2, r_a2, 500_000_000)));
    let idx_a2 = tree.append_bytes(&c_a_change).unwrap();
    assert_eq!(idx_a2, 2);

    // 2. User A spends change note c_a_change (index 2): 0.3 SOL out, 0.2 SOL change note c_a3
    let (sk_a3, nk_a3, r_a3) = gen_note(0xA3);
    let pre_a3 = a.pre_commit(sk_a3, nk_a3, r_a3);
    let (sibs_a2, root_after_a2) = tree.proof(idx_a2).unwrap();
    let w_a_spend_change = Witness {
        sk: sk_a2, nk: nk_a2, r: r_a2,
        v_in: 500_000_000, v_out: 200_000_000, pre_out: pre_a3,
        index: idx_a2, siblings: sibs_a2,
    };
    let (r2, c_a_change2) = prove_and_export(
        "a-spend-change", &format!("{base}/a-spend-change"), &w_a_spend_change, &recip_a, 300_000_000, 0, 42, 0x32,
    );
    assert_eq!(r2, encode_digest(&root_after_a2));
    assert_eq!(c_a_change2, encode_digest(&a.leaf(sk_a3, nk_a3, r_a3, 200_000_000)));
    let idx_a3 = tree.append_bytes(&c_a_change2).unwrap();
    assert_eq!(idx_a3, 3);

    // 3. User B public top-up (+0.2 SOL into 0.8 SOL note -> 1.0 SOL note)
    let (sk_b2, nk_b2, r_b2) = gen_note(0xB2);
    let pre_b2 = a.pre_commit(sk_b2, nk_b2, r_b2);
    let (sibs_b, root_after_a3) = tree.proof(idx_b).unwrap();
    let recip_b: [u8; 32] = [0x62; 32]; // matches payer_b in harness
    let w_b_topup = Witness {
        sk: sk_b, nk: nk_b, r: r_b,
        v_in: 800_000_000, v_out: 1_000_000_000, pre_out: pre_b2,
        index: idx_b, siblings: sibs_b,
    };
    let (r3, c_b_topup) = prove_and_export(
        "t192-topup", &format!("{base}/t192-topup"), &w_b_topup, &recip_b, 200_000_000, 1, 42, 0x33,
    );
    assert_eq!(r3, encode_digest(&root_after_a3));
    let idx_b2 = tree.append_bytes(&c_b_topup).unwrap();
    assert_eq!(idx_b2, 4);

    // 4. Private transfer, P3a fee-only (F1): A spends c_a_change2 (0.2 SOL), pays exactly the 0.0001 SOL fee to the
    //    float PDA as the proof's recipient, and keeps 0.1999 SOL in a new owner note. The recipient is the float PDA of
    //    the Mollusk harness program id [0x9e; 32] (`[b"float-r4"]` -> HFe4GNPmV2i5QC8yvLnz2sbNdKYsdogzbf2FCGHo8qkD).
    let float_mollusk: [u8; 32] = [
        0xf1, 0x7b, 0x05, 0x96, 0xd0, 0x5e, 0x34, 0x4b, 0x4f, 0xec, 0x56, 0xf8, 0x88, 0x36, 0xe5, 0x92,
        0xd1, 0x9a, 0x07, 0x6e, 0xb2, 0x54, 0x2d, 0x49, 0xaa, 0x3c, 0x65, 0xe9, 0x0e, 0xc3, 0xbb, 0xc2,
    ];
    const FEE: u64 = 100_000;
    let (sk_c, nk_c, r_c) = gen_note(0xC1);
    let pre_c = a.pre_commit(sk_c, nk_c, r_c);
    let (sibs_a3, root_after_b2) = tree.proof(idx_a3).unwrap();
    let w_xfer = Witness {
        sk: sk_a3, nk: nk_a3, r: r_a3,
        v_in: 200_000_000, v_out: 200_000_000 - FEE, pre_out: pre_c,
        index: idx_a3, siblings: sibs_a3,
    };
    // P3b: two relayed fee-only proofs of the same note (run on copies, never appended): amount = fee + kmax
    // (1,700,560 = 100,000 + 1,120,560 + 5,000 x 96), and amount = fee + 500,000 (K clamped to the room).
    for (name, amt, seed) in [("fee-only-relayed", 1_700_560u64, 0x36u8), ("fee-only-clamp", 600_000u64, 0x37u8)] {
        let w = Witness {
            sk: sk_a3, nk: nk_a3, r: r_a3,
            v_in: 200_000_000, v_out: 200_000_000 - amt, pre_out: pre_c,
            index: idx_a3, siblings: sibs_a3.clone(),
        };
        let (r, _) = prove_and_export(name, &format!("{base}/{name}"), &w, &float_mollusk, amt, 0, 42, seed);
        assert_eq!(r, encode_digest(&root_after_b2));
    }
    let (r4, c_xfer) = prove_and_export(
        "private-xfer", &format!("{base}/private-xfer"), &w_xfer, &float_mollusk, FEE, 0, 42, 0x34,
    );
    assert_eq!(r4, encode_digest(&root_after_b2));
    let idx_xfer = tree.append_bytes(&c_xfer).unwrap();
    assert_eq!(idx_xfer, 5);

    // Save deposit commitments [C_A, C_B] so harness deposits them on-chain with zero fixtures!
    let mut deposits = Vec::with_capacity(72);
    deposits.extend_from_slice(&encode_digest(&c_a));
    deposits.extend_from_slice(&encode_digest(&c_b));
    fs::write(format!("{base}/deposits-ab.bin"), &deposits).unwrap();

    // 5. Standalone T128 exit (q=28) against its own real 1-deposit tree [C_128]
    let mut tree128 = NoteTree::new();
    let (sk_128, nk_128, r_128) = gen_note(0xD1);
    let c_128 = a.leaf(sk_128, nk_128, r_128, 1_000_000_000);
    let idx_128 = tree128.append(c_128).unwrap();
    let (sibs_128, root_128) = tree128.proof(idx_128).unwrap();
    let (sk_128_out, nk_128_out, r_128_out) = gen_note(0xD2);
    let w_128 = Witness {
        sk: sk_128, nk: nk_128, r: r_128,
        v_in: 1_000_000_000, v_out: 500_000_000,
        pre_out: a.pre_commit(sk_128_out, nk_128_out, r_128_out),
        index: idx_128, siblings: sibs_128,
    };
    let (r5, _) = prove_and_export(
        "t128-exit", &format!("{base}/t128-exit"), &w_128, &recip_a, 500_000_000, 0, 28, 0x35,
    );
    assert_eq!(r5, encode_digest(&root_128));
    fs::write(format!("{base}/deposit-128.bin"), encode_digest(&c_128)).unwrap();

    println!("DONE: generated all 5 real-NoteTree E2E streaming bundles in {base}");
}
