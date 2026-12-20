//! Generate deterministic real-NoteTree streaming proof bundles for concurrency tests:
//!   - Part A (`out/conc-e2e/part-a/`): Mollusk interleaving tests (A1..A5)
//!   - Part B (`out/conc-e2e/part-b/`): Real localnet validator parallel test (9 users + double-spend)

use std::fs;
use std::time::Instant;

use p3_field::PrimeField64;
use p3_uni_stark::prove;
use pool_stmt::air::Witness;
use pool_stmt::notetree::{encode_digest, NoteTree};
use pool_stmt::t128s10::*;
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

fn gen_note(seed: u8) -> ([Val; DIGEST], [Val; DIGEST], [Val; DIGEST]) {
    let mut rng = StdRng::from_seed([seed; 32]);
    let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random::<Val>()) };
    (rnd(), rnd(), rnd())
}

fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for &x in b {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", x);
    }
    s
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
) -> ([u8; 36], [u8; 36], [u8; 36]) {
    let t0 = Instant::now();
    let a = air();
    let (trace, pis) = a.generate(w, recipient, 1, pub_amount, pub_sign);
    let pis_u64: Vec<u64> = pis.iter().map(|v| v.as_canonical_u64()).collect();
    let d = pool_stmt::statement_digest(&pis_u64);
    let bind = pool_stmt::witness_blinding(&w.sk, &w.nk, &w.r, w.v_in, w.index, &w.siblings);
    let config =
        prover_config_with_queries(&[os_seed_byte; 32], &d, &bind, LOG_ARITY, LOG_FINAL, num_queries);
    let proof: ProverProof = prove(&config, &a, trace, &pis).expect("prove");
    let proof_bytes = postcard::to_allocvec(&proof).unwrap();
    let mut vproof: Proof = postcard::from_bytes(&proof_bytes).unwrap();

    let (setup, queries) =
        pool_stmt::streaming::prepare_with_queries(&vproof, &pis, num_queries).unwrap();
    let sb = postcard::to_allocvec(&setup).unwrap();
    let stream_setup_bin =
        pool_stmt::wire::encode(&sb, pool_stmt::streaming::SETUP_FRAME_BYTES).unwrap();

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
        setup
            .verify_cached_for(q, num_queries, wire, &mut cache)
            .unwrap();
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
    let input = pool_stmt::setup::Input {
        proof: vproof,
        public: pis.clone(),
    };
    let setup_input_bin = pool_stmt::binwire::encode_input(&input).unwrap();
    fs::write(format!("{cached_dir}/setup-input.bin"), &setup_input_bin).unwrap();
    fs::write(format!("{packed_dir}/stream-setup.bin"), &stream_setup_bin).unwrap();

    let root_bytes = encode_digest(&core::array::from_fn(|i| pis[i]));
    let nf_bytes = encode_digest(&core::array::from_fn(|i| pis[9 + i]));
    let cout_bytes = encode_digest(&core::array::from_fn(|i| pis[35 + i]));
    println!(
        "[{name}] q={num_queries} sign={pub_sign} amt={pub_amount} setup_in={} B packed={} B total={} B time={:.2}s",
        setup_input_bin.len(),
        packed_total,
        setup_input_bin.len() + packed_total,
        t0.elapsed().as_secs_f64()
    );
    (root_bytes, nf_bytes, cout_bytes)
}

fn main() {
    let base = std::env::var("OUT_BASE")
        .unwrap_or_else(|_| format!("{}/../../out/conc-e2e", env!("CARGO_MANIFEST_DIR")));
    let part_a = format!("{base}/part-a");
    let part_b = format!("{base}/part-b");
    fs::create_dir_all(&part_a).unwrap();
    fs::create_dir_all(&part_b).unwrap();
    let a = air();

    // =========================================================================
    // PART A: Mollusk interleaving tests (A1..A5)
    // =========================================================================
    let mut tree_a = NoteTree::new();

    // Initial deposits: A (1.0 SOL, idx 0), E (0.8 SOL, idx 1)
    let (sk_a, nk_a, r_a) = gen_note(0x11);
    let c_a = a.leaf(sk_a, nk_a, r_a, 1_000_000_000);
    let idx_a = tree_a.append(c_a).unwrap();

    let (sk_e, nk_e, r_e) = gen_note(0x15);
    let c_e = a.leaf(sk_e, nk_e, r_e, 800_000_000);
    let idx_e = tree_a.append(c_e).unwrap();

    // Proof A against root_ae (older root!)
    let (sk_a_out, nk_a_out, r_a_out) = gen_note(0x21);
    let pre_a_out = a.pre_commit(sk_a_out, nk_a_out, r_a_out);
    let (sibs_a, root_ae) = tree_a.proof(idx_a).unwrap();
    let recip_a: [u8; 32] = [0xAA; 32];
    let w_a = Witness {
        sk: sk_a,
        nk: nk_a,
        r: r_a,
        v_in: 1_000_000_000,
        v_out: 500_000_000,
        pre_out: pre_a_out,
        index: idx_a,
        siblings: sibs_a,
    };
    let (ra, _nfa, c_a_change) = prove_and_export(
        "part-a/a-exit",
        &format!("{part_a}/a-exit"),
        &w_a,
        &recip_a,
        500_000_000,
        0,
        42,
        0x41,
    );
    assert_eq!(ra, encode_digest(&root_ae));

    // Deposits B, C, D while A is mid-queries
    let (sk_b, nk_b, r_b) = gen_note(0x12);
    let c_b = a.leaf(sk_b, nk_b, r_b, 400_000_000);
    tree_a.append(c_b).unwrap();

    let (sk_c, nk_c, r_c) = gen_note(0x13);
    let c_c = a.leaf(sk_c, nk_c, r_c, 300_000_000);
    tree_a.append(c_c).unwrap();

    let (sk_d, nk_d, r_d) = gen_note(0x14);
    let c_d = a.leaf(sk_d, nk_d, r_d, 200_000_000);
    tree_a.append(c_d).unwrap();

    // Proof E against root_aebcd (with change)
    let (sk_e_out, nk_e_out, r_e_out) = gen_note(0x25);
    let pre_e_out = a.pre_commit(sk_e_out, nk_e_out, r_e_out);
    let (sibs_e, root_aebcd) = tree_a.proof(idx_e).unwrap();
    let recip_e: [u8; 32] = [0xEE; 32];
    let w_e = Witness {
        sk: sk_e,
        nk: nk_e,
        r: r_e,
        v_in: 800_000_000,
        v_out: 500_000_000,
        pre_out: pre_e_out,
        index: idx_e,
        siblings: sibs_e,
    };
    let (re, _nfe, c_e_change) = prove_and_export(
        "part-a/e-exit",
        &format!("{part_a}/e-exit"),
        &w_e,
        &recip_e,
        300_000_000,
        0,
        42,
        0x45,
    );
    assert_eq!(re, encode_digest(&root_aebcd));

    // Also generate a second proof for A's SAME note (different recipient) for A2 double-spend test
    let (sk_a_out2, nk_a_out2, r_a_out2) = gen_note(0x22);
    let pre_a_out2 = a.pre_commit(sk_a_out2, nk_a_out2, r_a_out2);
    let recip_a2: [u8; 32] = [0xAB; 32];
    let w_a2 = Witness {
        sk: sk_a,
        nk: nk_a,
        r: r_a,
        v_in: 1_000_000_000,
        v_out: 500_000_000,
        pre_out: pre_a_out2,
        index: idx_a,
        siblings: sibs_a,
    };
    let (ra2, nfa2, _c_a_change2) = prove_and_export(
        "part-a/a-exit-alt",
        &format!("{part_a}/a-exit-alt"),
        &w_a2,
        &recip_a2,
        500_000_000,
        0,
        42,
        0x42,
    );
    assert_eq!(ra2, ra);
    assert_eq!(nfa2, _nfa);

    // Save Part A deposit commitments: [c_a, c_e, c_b, c_c, c_d]
    let mut part_a_deps = Vec::with_capacity(5 * 36);
    for c in [&c_a, &c_e, &c_b, &c_c, &c_d] {
        part_a_deps.extend_from_slice(&encode_digest(c));
    }
    fs::write(format!("{part_a}/deposits-aebcd.bin"), &part_a_deps).unwrap();
    // Save expected final changes [c_e_change, c_a_change]
    let mut part_a_changes = Vec::with_capacity(2 * 36);
    part_a_changes.extend_from_slice(&c_e_change);
    part_a_changes.extend_from_slice(&c_a_change);
    fs::write(format!("{part_a}/changes-ea.bin"), &part_a_changes).unwrap();

    // Generate 260 valid canonical commitments for A3 root-ring rollover
    let mut rollover_cms = Vec::with_capacity(260 * 36);
    let mut rng = StdRng::from_seed([0x99; 32]);
    for _ in 0..260 {
        let cm: [Val; DIGEST] = core::array::from_fn(|_| rng.random::<Val>());
        rollover_cms.extend_from_slice(&encode_digest(&cm));
    }
    fs::write(format!("{part_a}/rollover-260.bin"), &rollover_cms).unwrap();

    // =========================================================================
    // PART B: Real solana-test-validator parallel test (6 withdrawals + 3 deposits)
    // =========================================================================
    let mut tree_b = NoteTree::new();
    let withdraw_specs: [(u64, u64); 6] = [
        (500_000_000, 300_000_000),  // U0: dep 0.50, exit 0.30, change 0.20
        (600_000_000, 400_000_000),  // U1: dep 0.60, exit 0.40, change 0.20
        (700_000_000, 250_000_000),  // U2: dep 0.70, exit 0.25, change 0.45
        (800_000_000, 500_000_000),  // U3: dep 0.80, exit 0.50, change 0.30
        (900_000_000, 350_000_000),  // U4: dep 0.90, exit 0.35, change 0.55
        (1_000_000_000, 450_000_000), // U5: dep 1.00, exit 0.45, change 0.55
    ];
    let mut notes_b = Vec::new();
    let mut init_deps_json = Vec::new();
    for (i, &(v_in, _)) in withdraw_specs.iter().enumerate() {
        let (sk, nk, r) = gen_note(0x60 + i as u8);
        let cm = a.leaf(sk, nk, r, v_in);
        let idx = tree_b.append(cm).unwrap();
        assert_eq!(idx, i as u32);
        let cm_bytes = encode_digest(&cm);
        init_deps_json.push(format!(
            "{{\"user\":{i},\"amount\":{v_in},\"commitment\":\"{}\"}}",
            hex(&cm_bytes)
        ));
        notes_b.push((sk, nk, r, v_in, idx));
    }

    let mut withdrawals_json = Vec::new();
    for (i, &(v_in, v_exit)) in withdraw_specs.iter().enumerate() {
        let (sk, nk, r, _, idx) = notes_b[i];
        let (sk_out, nk_out, r_out) = gen_note(0x70 + i as u8);
        let pre_out = a.pre_commit(sk_out, nk_out, r_out);
        let (sibs, root_6) = tree_b.proof(idx).unwrap();
        let recip: [u8; 32] = core::array::from_fn(|j| (0xB0u8.wrapping_add(i as u8)).wrapping_add((j as u8).wrapping_mul(13)));
        let w = Witness {
            sk,
            nk,
            r,
            v_in,
            v_out: v_in - v_exit,
            pre_out,
            index: idx,
            siblings: sibs,
        };
        let bdir = format!("{part_b}/u{i}");
        let (r_bytes, nf_bytes, cout_bytes) = prove_and_export(
            &format!("part-b/u{i}"),
            &bdir,
            &w,
            &recip,
            v_exit,
            0,
            42,
            0x80 + i as u8,
        );
        assert_eq!(r_bytes, encode_digest(&root_6));
        withdrawals_json.push(format!(
            "{{\"user\":{i},\"dir\":\"u{i}\",\"v_in\":{v_in},\"pub_amount\":{v_exit},\"recipient\":\"{}\",\"root\":\"{}\",\"nf\":\"{}\",\"c_out\":\"{}\"}}",
            hex(&recip),
            hex(&r_bytes),
            hex(&nf_bytes),
            hex(&cout_bytes)
        ));
    }

    // 3 concurrent deposit-only users (U6, U7, U8)
    let extra_dep_specs: [u64; 3] = [150_000_000, 250_000_000, 350_000_000];
    let mut extra_deps_json = Vec::new();
    for (j, &amt) in extra_dep_specs.iter().enumerate() {
        let (sk, nk, r) = gen_note(0xA0 + j as u8);
        let cm = a.leaf(sk, nk, r, amt);
        let cm_bytes = encode_digest(&cm);
        extra_deps_json.push(format!(
            "{{\"user\":{},\"amount\":{amt},\"commitment\":\"{}\"}}",
            6 + j,
            hex(&cm_bytes)
        ));
    }

    let manifest = format!(
        "{{\n  \"program_id_hex\": \"{}\",\n  \"initial_deposits\": [\n    {}\n  ],\n  \"withdrawals\": [\n    {}\n  ],\n  \"concurrent_deposits\": [\n    {}\n  ]\n}}\n",
        hex(&pool_stmt::POOL_PROGRAM_ID),
        init_deps_json.join(",\n    "),
        withdrawals_json.join(",\n    "),
        extra_deps_json.join(",\n    "),
    );
    fs::write(format!("{part_b}/manifest.json"), manifest).unwrap();
    println!("DONE: generated all concurrency bundles in {base}");
}
