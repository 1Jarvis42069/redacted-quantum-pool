//! Native T192 benchmark binary: measures deposit note, withdraw prove time, verify time,
//! proof byte sizes, Rust heap peak (via TrackingAlloc), and OS maxrss.
//! Uses the exact same deterministic seed/inputs as the wasm32 runner for apples-to-apples comparison.

use std::fs;
use std::time::Instant;

use pool_browser_prover::{
    T192_NUM_QUERIES, build_notetree_proof, heap_current_bytes, heap_peak_bytes, heap_reset_peak,
    make_deposit_note, make_witness_with_path, prepare_onchain_bundle_t192, prove_withdraw_t192,
    prove_withdraw_t192_stock, verify_withdraw_t192,
};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let use_stock = args.iter().any(|a| a == "--stock");
    let out_dir = args.iter().skip(1).find(|a| !a.starts_with("--")).cloned();
    let witness_seed = [0x11u8; 32];
    let os_rand = [0x22u8; 32];
    let recipient: [u8; 32] = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));
    let v_in: u64 = 1_000_000_000;
    let pub_amount: u64 = 500_000_000;
    let v_out: u64 = v_in - pub_amount;
    let pub_sign: u8 = 0; // exit
    let mode: u8 = 1;

    // 1. Deposit note A (user A) + note B (user B) -> real NoteTree path
    heap_reset_peak();
    let t0 = Instant::now();
    let note = make_deposit_note(witness_seed, v_in);
    let t_deposit_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let deposit_peak = heap_peak_bytes();
    let note_b = make_deposit_note([0x33u8; 32], 500_000_000);
    let leaves = [note.commitment_bytes, note_b.commitment_bytes];
    let (siblings, live_root) = build_notetree_proof(&leaves, 0).expect("notetree proof");

    // 2. Withdraw proof (T192, q=42) against live NoteTree root
    // A-D7: a partial exit (v_out > 0) must name pre_out; the wasm runner (scripts/run-wasm.mjs) passes the same
    // explicit value, note B's commitment (any canonical digest works for the wasm-vs-native comparison).
    let pre_out = pool_stmt::notetree::decode_digest(&note_b.commitment_bytes).expect("canonical pre_out");
    let w = make_witness_with_path(witness_seed, v_in, v_out, 0, siblings, Some(pre_out));
    heap_reset_peak();
    let t1 = Instant::now();
    let (proof_postcard, public_bin) = if use_stock {
        prove_withdraw_t192_stock(&w, &recipient, mode, pub_amount, pub_sign, &os_rand)
            .expect("stock prove")
    } else {
        prove_withdraw_t192(&w, &recipient, mode, pub_amount, pub_sign, &os_rand)
            .expect("streaming prove")
    };
    let t_prove_s = t1.elapsed().as_secs_f64();
    let prove_heap_peak = heap_peak_bytes();
    let prove_heap_after = heap_current_bytes();

    // 3. Local verify + tampered verify
    let t2 = Instant::now();
    verify_withdraw_t192(&proof_postcard, &public_bin).expect("verify");
    let t_verify_ms = t2.elapsed().as_secs_f64() * 1000.0;

    let mut tampered = proof_postcard.clone();
    tampered[10] ^= 1;
    let tamper_rejected = verify_withdraw_t192(&tampered, &public_bin).is_err();
    assert!(tamper_rejected, "tampered proof was not rejected!");

    // 4. Prepare on-chain streaming bundle (setup-input + 42 packed queries)
    let t3 = Instant::now();
    let bundle = prepare_onchain_bundle_t192(&proof_postcard, &public_bin).expect("bundle");
    let t_bundle_ms = t3.elapsed().as_secs_f64() * 1000.0;
    let packed_total: usize = bundle.packed_queries.iter().map(|q| q.len()).sum();

    // Assert proof's public root matches live NoteTree root byte-for-byte
    let mut proof_root = [0u8; 36];
    for i in 0..9 {
        let v = u64::from_le_bytes(public_bin[i * 8..(i + 1) * 8].try_into().unwrap()) as u32;
        proof_root[i * 4..(i + 1) * 4].copy_from_slice(&v.to_le_bytes());
    }
    assert_eq!(proof_root, live_root, "proof root does not match live NoteTree root");

    if let Some(dir) = out_dir {
        let cached = format!("{dir}/cached");
        let packed = format!("{dir}/full-packed");
        fs::create_dir_all(&cached).unwrap();
        fs::create_dir_all(&packed).unwrap();
        fs::write(format!("{dir}/leaves.bin"), leaves.concat()).unwrap();
        fs::write(format!("{dir}/root.bin"), live_root).unwrap();
        fs::write(format!("{dir}/proof.postcard"), &bundle.proof_postcard).unwrap();
        fs::write(format!("{dir}/public.bin"), &bundle.public_bin).unwrap();
        fs::write(format!("{cached}/setup-input.bin"), &bundle.setup_input_bin).unwrap();
        fs::write(format!("{packed}/stream-setup.bin"), &bundle.stream_setup_bin).unwrap();
        for (q, qb) in bundle.packed_queries.iter().enumerate() {
            fs::write(format!("{packed}/query-{q:02}.bin"), qb).unwrap();
        }
    }

    let parallel = cfg!(feature = "parallel");
    let variant = if use_stock { "stock" } else { "streaming" };
    println!("{{");
    println!(
        "  \"mode\": \"{}-{}\",",
        if parallel { "native-parallel" } else { "native-single" },
        variant
    );
    println!("  \"num_queries\": {},", T192_NUM_QUERIES);
    println!("  \"deposit_note_ms\": {:.3},", t_deposit_ms);
    println!("  \"deposit_heap_peak_bytes\": {},", deposit_peak);
    println!("  \"deposit_commitment_hex\": \"{}\",", note.commitment_bytes.iter().map(|b| format!("{b:02x}")).collect::<String>());
    println!("  \"prove_s\": {:.4},", t_prove_s);
    println!("  \"prove_heap_peak_bytes\": {},", prove_heap_peak);
    println!("  \"prove_heap_after_bytes\": {},", prove_heap_after);
    println!("  \"verify_ms\": {:.3},", t_verify_ms);
    println!("  \"tamper_rejected\": {},", tamper_rejected);
    println!("  \"bundle_ms\": {:.3},", t_bundle_ms);
    println!("  \"proof_postcard_bytes\": {},", proof_postcard.len());
    println!("  \"public_bin_bytes\": {},", public_bin.len());
    println!("  \"setup_input_bytes\": {},", bundle.setup_input_bin.len());
    println!("  \"stream_setup_bytes\": {},", bundle.stream_setup_bin.len());
    println!("  \"packed_queries_total_bytes\": {}", packed_total);
    println!("}}");
}
