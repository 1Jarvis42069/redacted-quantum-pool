//! In-browser (wasm32) and native T192 pool prover (deposit note + withdraw proof).
//! Built against pool-stmt (T128 salt10 / NarrowAir / q=42 for T192) without modifying reviewer-float/work.
#![cfg_attr(
    all(target_arch = "wasm32", target_feature = "atomics"),
    feature(stdarch_wasm_atomic_wait)
)]

#[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
pub mod fri_fold;
pub mod streaming_pcs;
pub mod wasm_pool;

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

use p3_field::{PrimeCharacteristicRing, PrimeField32, PrimeField64};
use p3_uni_stark::{prove, verify_with_log_quotient_chunks};
use pool_stmt::air::{DEPTH, Witness};
use pool_stmt::t128s10::{
    self, DIGEST, LOG_ARITY, LOG_FINAL, LOG_QUOTIENT_CHUNKS, Proof, ProverProof, Val, air,
    try_prover_config_with_domain, try_verifier_config_with_domain,
};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

include!(concat!(env!("OUT_DIR"), "/build_domain.rs"));

const _: () = {
    let a = BUILD_GENESIS;
    let b = pool_stmt::CLUSTER_GENESIS_HASH;
    assert!(a.len() == b.len(), "BUILD_GENESIS length mismatch with pool_stmt::CLUSTER_GENESIS_HASH");
    let mut i = 0;
    while i < a.len() {
        assert!(a[i] == b[i], "BUILD_GENESIS mismatch with pool_stmt::CLUSTER_GENESIS_HASH");
        i += 1;
    }
};

pub const T192_NUM_QUERIES: usize = 42;

/// Canonical JSON metadata describing the exact deployment domain compiled into this prover (A-D1).
pub fn build_domain_json() -> String {
    let genesis = core::str::from_utf8(BUILD_GENESIS).expect("ascii genesis");
    let dom = pool_stmt::pool_dom_for(
        pool_stmt::SecuritySuite::T192,
        &BUILD_PROGRAM_ID,
        BUILD_GENESIS,
    );
    let dom_str = core::str::from_utf8(&dom).expect("ascii domain");
    format!(
        "{{\"version\":1,\"protocol\":\"QPOOL/v1\",\"suite\":\"T192\",\"queries\":{T192_NUM_QUERIES},\"programIdHex\":\"{BUILD_PROGRAM_ID_HEX}\",\"cluster\":\"{BUILD_CLUSTER}\",\"genesis\":\"{genesis}\",\"domain\":\"{dom_str}\"}}"
    )
}

/// Global tracking allocator: wraps System (dlmalloc on wasm32, libc malloc on native)
/// to measure exact live and peak Rust heap allocation in bytes.
pub struct TrackingAlloc;

static ALLOC_CURRENT: AtomicUsize = AtomicUsize::new(0);
static ALLOC_PEAK: AtomicUsize = AtomicUsize::new(0);

fn update_peak(cur: usize) {
    let mut prev = ALLOC_PEAK.load(Ordering::Relaxed);
    while cur > prev {
        match ALLOC_PEAK.compare_exchange_weak(prev, cur, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => break,
            Err(actual) => prev = actual,
        }
    }
}

unsafe impl GlobalAlloc for TrackingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            let cur = ALLOC_CURRENT.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            update_peak(cur);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) };
        ALLOC_CURRENT.fetch_sub(layout.size(), Ordering::Relaxed);
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            if new_size >= layout.size() {
                let diff = new_size - layout.size();
                let cur = ALLOC_CURRENT.fetch_add(diff, Ordering::Relaxed) + diff;
                update_peak(cur);
            } else {
                let diff = layout.size() - new_size;
                ALLOC_CURRENT.fetch_sub(diff, Ordering::Relaxed);
            }
        }
        new_ptr
    }
}

#[global_allocator]
static GLOBAL: TrackingAlloc = TrackingAlloc;

pub fn heap_current_bytes() -> usize {
    ALLOC_CURRENT.load(Ordering::Relaxed)
}

pub fn heap_peak_bytes() -> usize {
    ALLOC_PEAK.load(Ordering::Relaxed)
}

pub fn heap_reset_peak() {
    let cur = ALLOC_CURRENT.load(Ordering::Relaxed);
    ALLOC_PEAK.store(cur, Ordering::Relaxed);
}

/// Deposit note output: commitment C = leaf(sk, nk, r, value) encoded as 9 x u32 LE (36 bytes).
pub struct DepositNote {
    pub sk: [Val; DIGEST],
    pub nk: [Val; DIGEST],
    pub r: [Val; DIGEST],
    pub value: u64,
    pub commitment: [Val; DIGEST],
    pub commitment_bytes: [u8; 36],
}

pub fn make_deposit_note(seed: [u8; 32], value: u64) -> DepositNote {
    let a = air();
    let mut rng = StdRng::from_seed(seed);
    let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random::<Val>()) };
    let (sk, nk, r) = (rnd(), rnd(), rnd());
    let commitment = a.leaf(sk, nk, r, value);
    let mut commitment_bytes = [0u8; 36];
    for i in 0..DIGEST {
        commitment_bytes[i * 4..(i + 1) * 4].copy_from_slice(&commitment[i].as_canonical_u32().to_le_bytes());
    }
    DepositNote { sk, nk, r, value, commitment, commitment_bytes }
}

/// Build a real Merkle inclusion path (`siblings[20]` and `root`, each 36 B canonical KoalaBear)
/// from an ordered list of on-chain note commitments (`36 B` each).
pub fn build_notetree_proof(
    leaves: &[[u8; 36]],
    leaf_index: u32,
) -> Result<([[Val; DIGEST]; DEPTH], [u8; 36]), &'static str> {
    let mut tree = pool_stmt::notetree::NoteTree::new();
    for cm in leaves {
        tree.append_bytes(cm).ok_or("invalid commitment or tree full")?;
    }
    let (siblings, root) = tree.proof(leaf_index).ok_or("leaf_index out of range")?;
    let root_bytes = pool_stmt::notetree::encode_digest(&root);
    Ok((siblings, root_bytes))
}

/// Deterministic witness builder taking a REAL Merkle path (`leaf_index`, `siblings`) from a live `NoteTree`.
/// Derives `(sk, nk, r)` identically to `make_deposit_note(seed, v_in)` so a deposited note opens directly.
pub fn make_witness_with_path(
    seed: [u8; 32],
    v_in: u64,
    v_out: u64,
    leaf_index: u32,
    siblings: [[Val; DIGEST]; DEPTH],
    pre_out_override: Option<[Val; DIGEST]>,
) -> Witness<Val, DIGEST> {
    let mut rng = StdRng::from_seed(seed);
    let mut rnd = || -> [Val; DIGEST] { core::array::from_fn(|_| rng.random::<Val>()) };
    let (sk, nk, r, default_pre_out) = (rnd(), rnd(), rnd(), rnd());
    let pre_out = pre_out_override.unwrap_or(default_pre_out);
    Witness { sk, nk, r, v_in, v_out, pre_out, index: leaf_index, siblings }
}

/// Complete T192 proof + on-chain streaming bundle (setup-input, stream-setup, 42 packed cached queries).
pub struct T192ProofBundle {
    pub proof_postcard: Vec<u8>,
    pub public_bin: Vec<u8>,
    pub setup_input_bin: Vec<u8>,
    pub stream_setup_bin: Vec<u8>,
    /// 89 entries: 42 full queries (op 23), 5 cap proofs (op 25), 42 capped bottom queries (op 24).
    pub packed_queries: Vec<Vec<u8>>,
}

pub fn prove_withdraw_t192_stock(
    w: &Witness<Val, DIGEST>,
    recipient: &[u8; 32],
    mode: u8,
    pub_amount: u64,
    pub_sign: u8,
    os_rand: &[u8; 32],
) -> Result<(Vec<u8>, Vec<u8>), &'static str> {
    let a = air();
    let (trace, pis) = a.generate(w, recipient, mode, pub_amount, pub_sign);
    let pis_u64: Vec<u64> = pis.iter().map(|v| v.as_canonical_u64()).collect();
    let d = pool_stmt::statement_digest(&pis_u64);
    let bind = pool_stmt::witness_blinding(&w.sk, &w.nk, &w.r, w.v_in, w.index, &w.siblings);
    let config = try_prover_config_with_domain(
        os_rand,
        &d,
        &bind,
        LOG_ARITY,
        LOG_FINAL,
        T192_NUM_QUERIES,
        &BUILD_PROGRAM_ID,
        BUILD_GENESIS,
    )?;
    let proof: ProverProof = prove(&config, &a, trace, &pis).map_err(|_| "prove failed")?;
    let proof_postcard = postcard::to_allocvec(&proof).map_err(|_| "postcard encode failed")?;
    let public_bin: Vec<u8> = pis_u64.iter().flat_map(|x| x.to_le_bytes()).collect();
    Ok((proof_postcard, public_bin))
}

pub fn prove_withdraw_t192(
    w: &Witness<Val, DIGEST>,
    recipient: &[u8; 32],
    mode: u8,
    pub_amount: u64,
    pub_sign: u8,
    os_rand: &[u8; 32],
) -> Result<(Vec<u8>, Vec<u8>), &'static str> {
    let a = air();
    let (trace, pis) = a.generate(w, recipient, mode, pub_amount, pub_sign);
    let pis_u64: Vec<u64> = pis.iter().map(|v| v.as_canonical_u64()).collect();
    let d = pool_stmt::statement_digest(&pis_u64);
    let bind = pool_stmt::witness_blinding(&w.sk, &w.nk, &w.r, w.v_in, w.index, &w.siblings);
    let config = streaming_pcs::streaming_prover_config_for(
        os_rand,
        &d,
        &bind,
        LOG_ARITY,
        LOG_FINAL,
        T192_NUM_QUERIES,
        &BUILD_PROGRAM_ID,
        BUILD_GENESIS,
    )?;
    let proof = prove(&config, &a, trace, &pis).map_err(|_| "streaming prove failed")?;
    let proof_postcard = postcard::to_allocvec(&proof).map_err(|_| "postcard encode failed")?;
    let public_bin: Vec<u8> = pis_u64.iter().flat_map(|x| x.to_le_bytes()).collect();
    Ok((proof_postcard, public_bin))
}

pub fn prepare_onchain_bundle_t192(
    proof_postcard: &[u8],
    public_bin: &[u8],
) -> Result<T192ProofBundle, &'static str> {
    let mut vproof: Proof = postcard::from_bytes(proof_postcard).map_err(|_| "proof decode failed")?;
    if public_bin.len() % 8 != 0 {
        return Err("invalid public_bin length");
    }
    let pis: Vec<Val> = public_bin
        .chunks_exact(8)
        .map(|b| Val::from_u64(u64::from_le_bytes(b.try_into().unwrap())))
        .collect();

    // 1. stream-setup.bin, then the Freeze 2 query wire (pool 9728fe8 prover/src/bin/gen-conc-bundles.rs):
    //    [0..42) full unpruned queries for op 23 (no cache), [42..47) the five op-25 cap proofs,
    //    [47..89) the 42 op-24 bottom queries cut at CAP_DEPTH. Each capped query is checked here against the sealed caps.
    let (setup, queries) = pool_stmt::streaming::prepare_with_queries_for(
        &vproof,
        &pis,
        T192_NUM_QUERIES,
        &BUILD_PROGRAM_ID,
        BUILD_GENESIS,
    )
    .map_err(|_| "streaming prepare failed")?;
    let sb = postcard::to_allocvec(&setup).map_err(|_| "setup postcard failed")?;
    let stream_setup_bin = pool_stmt::wire::encode(&sb, pool_stmt::streaming::SETUP_FRAME_BYTES)
        .map_err(|_| "wire encode setup failed")?;

    let mut packed_queries = Vec::with_capacity(2 * T192_NUM_QUERIES + 5);
    for full in queries.iter() {
        packed_queries.push(pool_stmt::packed::encode(full));
    }
    let d = pool_stmt::streaming::CAP_DEPTH;
    let mut caps = vec![[[0u8; 32]; 5]; T192_NUM_QUERIES];
    for t in 0..5 {
        let w = setup.cap_proof(t, d, &queries).map_err(|_| "cap proof failed")?;
        let nodes = setup.seal_cap(t, d, &w).map_err(|_| "seal cap failed")?;
        for q in 0..T192_NUM_QUERIES {
            caps[q][t] = nodes[q];
        }
        packed_queries.push(w.concat());
    }
    for (q, full) in queries.iter().enumerate() {
        let b = setup.bottom_query(d, full);
        setup
            .verify_query_capped(q, &b, d, &caps[q])
            .map_err(|_| "local verify_query_capped failed")?;
        packed_queries.push(pool_stmt::packed::encode(&b));
    }

    // 2. setup-input.bin (stripped proof + public values, binwire encoded)
    vproof.opening_proof.1.input_openings.clear();
    vproof.opening_proof.1.commit_phase_openings.clear();
    let input = pool_stmt::setup::Input { proof: vproof, public: pis };
    let setup_input_bin =
        pool_stmt::binwire::encode_input(&input).map_err(|_| "binwire encode_input failed")?;

    Ok(T192ProofBundle {
        proof_postcard: proof_postcard.to_vec(),
        public_bin: public_bin.to_vec(),
        setup_input_bin,
        stream_setup_bin,
        packed_queries,
    })
}

pub fn verify_withdraw_t192(proof_postcard: &[u8], public_bin: &[u8]) -> Result<(), &'static str> {
    let vproof: Proof = postcard::from_bytes(proof_postcard).map_err(|_| "proof decode failed")?;
    if public_bin.len() % 8 != 0 {
        return Err("invalid public_bin length");
    }
    let pis: Vec<Val> = public_bin
        .chunks_exact(8)
        .map(|b| Val::from_u64(u64::from_le_bytes(b.try_into().unwrap())))
        .collect();
    let vconfig = try_verifier_config_with_domain(
        LOG_ARITY,
        LOG_FINAL,
        T192_NUM_QUERIES,
        &BUILD_PROGRAM_ID,
        BUILD_GENESIS,
    )?;
    let a = air();
    verify_with_log_quotient_chunks(&vconfig, &a, &vproof, &pis, LOG_QUOTIENT_CHUNKS)
        .map_err(|_| "verify failed")
}

/// Serialize a T192ProofBundle into a simple length-prefixed binary blob for wasm -> JS transfer:
/// [u32 proof_len][proof][u32 pub_len][pub][u32 setup_in_len][setup_in][u32 stream_setup_len][stream_setup]
/// [u32 num_queries]([u32 q_len][q_bytes])...
pub fn encode_bundle(b: &T192ProofBundle) -> Vec<u8> {
    let mut out = Vec::new();
    let push_slice = |out: &mut Vec<u8>, s: &[u8]| {
        out.extend_from_slice(&(s.len() as u32).to_le_bytes());
        out.extend_from_slice(s);
    };
    push_slice(&mut out, &b.proof_postcard);
    push_slice(&mut out, &b.public_bin);
    push_slice(&mut out, &b.setup_input_bin);
    push_slice(&mut out, &b.stream_setup_bin);
    out.extend_from_slice(&(b.packed_queries.len() as u32).to_le_bytes());
    for q in &b.packed_queries {
        push_slice(&mut out, q);
    }
    out
}

// ============================================================================
// C-ABI exports for WebAssembly (and FFI)
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn wasm_alloc(len: usize) -> *mut u8 {
    let mut b = vec![0u8; len].into_boxed_slice();
    let ptr = b.as_mut_ptr();
    core::mem::forget(b);
    ptr
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn wasm_dealloc(ptr: *mut u8, len: usize) {
    if !ptr.is_null() && len > 0 {
        let _ = unsafe { Box::from_raw(core::ptr::slice_from_raw_parts_mut(ptr, len)) };
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn wasm_heap_current() -> usize {
    heap_current_bytes()
}

#[unsafe(no_mangle)]
pub extern "C" fn wasm_heap_peak() -> usize {
    heap_peak_bytes()
}

#[unsafe(no_mangle)]
pub extern "C" fn wasm_heap_reset_peak() {
    heap_reset_peak();
}

/// Computes a T192 deposit note commitment from a 32-byte seed and u64 value.
/// Writes 36 bytes (9 x u32 LE) to `out_ptr`. Returns 0 on success.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wasm_deposit_note(
    seed_ptr: *const u8,
    value_lo: u32,
    value_hi: u32,
    out_ptr: *mut u8,
) -> i32 {
    let seed: [u8; 32] = unsafe { core::slice::from_raw_parts(seed_ptr, 32) }
        .try_into()
        .unwrap();
    let value = (value_lo as u64) | ((value_hi as u64) << 32);
    let note = make_deposit_note(seed, value);
    unsafe { core::ptr::copy_nonoverlapping(note.commitment_bytes.as_ptr(), out_ptr, 36) };
    0
}

/// Computes a real 20-level Merkle inclusion path (`720 B` = 20 x 36 B) and `root` (`36 B`)
/// from `num_leaves` consecutive 36-byte commitments at `leaves_ptr`.
/// Returns 0 on success, negative on error.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wasm_notetree_proof(
    leaves_ptr: *const u8,
    num_leaves: u32,
    leaf_index: u32,
    siblings_out_ptr: *mut u8,
    root_out_ptr: *mut u8,
) -> i32 {
    if num_leaves == 0 || leaf_index >= num_leaves {
        return -1;
    }
    let raw = unsafe { core::slice::from_raw_parts(leaves_ptr, (num_leaves as usize) * 36) };
    let leaves: Vec<[u8; 36]> = raw
        .chunks_exact(36)
        .map(|c| c.try_into().unwrap())
        .collect();
    let (siblings, root_bytes) = match build_notetree_proof(&leaves, leaf_index) {
        Ok(x) => x,
        Err(_) => return -2,
    };
    let mut sib_bytes = [0u8; DEPTH * 36];
    for lvl in 0..DEPTH {
        let enc = pool_stmt::notetree::encode_digest(&siblings[lvl]);
        sib_bytes[lvl * 36..(lvl + 1) * 36].copy_from_slice(&enc);
    }
    unsafe {
        core::ptr::copy_nonoverlapping(sib_bytes.as_ptr(), siblings_out_ptr, DEPTH * 36);
        core::ptr::copy_nonoverlapping(root_bytes.as_ptr(), root_out_ptr, 36);
    }
    0
}

/// Proves a T192 withdrawal from a request containing a REAL Merkle path:
/// [0..32]    witness_seed (32 B; derives sk, nk, r identically to `wasm_deposit_note`)
/// [32..64]   os_rand (32 B)
/// [64..96]   recipient (32 B)
/// [96..104]  v_in (u64 LE)
/// [104..112] pub_amount (u64 LE)
/// [112]      pub_sign (u8: 0=exit, 1=top-up)
/// [113]      mode (u8: 1)
/// [114]      include_bundle (u8: 0 = proof+pub only, 1 = full on-chain bundle)
/// [115..119] leaf_index (u32 LE, < 2^20)
/// [119..839] siblings (20 x 36 B = 720 B canonical KoalaBear digests from live NoteTree)
/// [839..875] optional pre_out (36 B canonical KoalaBear digest; if omitted, derived from witness_seed)
/// Writes (ptr, len) of a heap-allocated output buffer to `out_ptr_out`, `out_len_out`.
/// Returns 0 on success, negative on error.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wasm_prove_t192(
    req_ptr: *const u8,
    req_len: usize,
    out_ptr_out: *mut u32,
    out_len_out: *mut u32,
) -> i32 {
    if req_len < 839 {
        return -1;
    }
    let req = unsafe { core::slice::from_raw_parts(req_ptr, req_len) };
    let witness_seed: [u8; 32] = req[0..32].try_into().unwrap();
    let os_rand: [u8; 32] = req[32..64].try_into().unwrap();
    let recipient: [u8; 32] = req[64..96].try_into().unwrap();
    let v_in = u64::from_le_bytes(req[96..104].try_into().unwrap());
    let pub_amount = u64::from_le_bytes(req[104..112].try_into().unwrap());
    let pub_sign = req[112];
    let mode = req[113];
    let include_bundle = req[114];
    let leaf_index = u32::from_le_bytes(req[115..119].try_into().unwrap());
    if leaf_index >= pool_stmt::notetree::TREE_CAPACITY {
        return -5;
    }
    let mut siblings = [[Val::ZERO; DIGEST]; DEPTH];
    for lvl in 0..DEPTH {
        let off = 119 + lvl * 36;
        let sb: [u8; 36] = req[off..off + 36].try_into().unwrap();
        siblings[lvl] = match pool_stmt::notetree::decode_digest(&sb) {
            Some(d) => d,
            None => return -6,
        };
    }
    let pre_out_override = if req_len >= 875 {
        let pb: [u8; 36] = req[839..875].try_into().unwrap();
        match pool_stmt::notetree::decode_digest(&pb) {
            Some(d) => Some(d),
            None => return -7,
        }
    } else {
        None
    };

    let v_out = if pub_sign == 0 {
        match v_in.checked_sub(pub_amount) {
            Some(v) => v,
            None => return -2,
        }
    } else {
        match v_in.checked_add(pub_amount) {
            Some(v) => v,
            None => return -2,
        }
    };
    if v_out > 0 && pre_out_override.is_none() {
        return -8;
    }

    let w = make_witness_with_path(witness_seed, v_in, v_out, leaf_index, siblings, pre_out_override);
    let (proof_postcard, public_bin) =
        match prove_withdraw_t192(&w, &recipient, mode, pub_amount, pub_sign, &os_rand) {
            Ok(x) => x,
            Err(_) => return -3,
        };

    let out_buf = if include_bundle != 0 {
        let bundle = match prepare_onchain_bundle_t192(&proof_postcard, &public_bin) {
            Ok(b) => b,
            Err(_) => return -4,
        };
        encode_bundle(&bundle)
    } else {
        let mut out = Vec::with_capacity(8 + proof_postcard.len() + public_bin.len());
        out.extend_from_slice(&(proof_postcard.len() as u32).to_le_bytes());
        out.extend_from_slice(&proof_postcard);
        out.extend_from_slice(&(public_bin.len() as u32).to_le_bytes());
        out.extend_from_slice(&public_bin);
        out
    };

    let mut boxed = out_buf.into_boxed_slice();
    let ptr = boxed.as_mut_ptr() as u32;
    let len = boxed.len() as u32;
    core::mem::forget(boxed);
    unsafe {
        *out_ptr_out = ptr;
        *out_len_out = len;
    }
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn wasm_domain(
    out_ptr_out: *mut u32,
    out_len_out: *mut u32,
) -> i32 {
    if out_ptr_out.is_null() || out_len_out.is_null() {
        return -1;
    }
    let boxed = build_domain_json().into_bytes().into_boxed_slice();
    let ptr = boxed.as_ptr() as u32;
    let len = boxed.len() as u32;
    core::mem::forget(boxed);
    unsafe {
        *out_ptr_out = ptr;
        *out_len_out = len;
    }
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn wasm_verify_t192(
    proof_ptr: *const u8,
    proof_len: usize,
    pub_ptr: *const u8,
    pub_len: usize,
) -> i32 {
    let proof = unsafe { core::slice::from_raw_parts(proof_ptr, proof_len) };
    let pub_bin = unsafe { core::slice::from_raw_parts(pub_ptr, pub_len) };
    match verify_withdraw_t192(proof, pub_bin) {
        Ok(()) => 0,
        Err(_) => -1,
    }
}

pub fn t192_params_summary() -> (usize, usize, usize, usize, usize) {
    (t128s10::HEIGHT, t128s10::LOG_BLOWUP, T192_NUM_QUERIES, LOG_ARITY, LOG_FINAL)
}

#[cfg(test)]
mod note_kat_tests {
    use super::*;

    fn to_u32s(v: &[Val; DIGEST]) -> [u32; DIGEST] {
        core::array::from_fn(|i| v[i].as_canonical_u32())
    }

    /// Known-answer vectors matching `site/packages/pool-sdk/test/vectors.test.ts` byte-for-byte (A-D8).
    /// Pins `rand::StdRng` + Plonky3 `StandardUniform` KoalaBear sampling across upgrades.
    #[test]
    fn note_derivation_known_answer_vectors() {
        let cases: &[([u8; 32], u64, [u32; 9], [u32; 9], [u32; 9], [u32; 9], &str)] = &[
            (
                [0x11u8; 32],
                1_000_000_000,
                [128147226, 877209810, 2046299974, 92526589, 1379530442, 712104596, 1057034565, 1031794840, 656545828],
                [1787026675, 1795068417, 253393668, 94245098, 105101913, 1112019503, 931010705, 1878782082, 263303132],
                [11874553, 771653389, 324024833, 13767335, 1610414465, 495681754, 862667880, 1284321209, 1820997698],
                [1716039143, 1526747189, 1327308402, 882349320, 1064259075, 1544452329, 2001018978, 2076997051, 67647092],
                "e7ad48663550005b721e1d4f08959734034e6f3fe9780e5c62204577bb75cc7b74360804",
            ),
            (
                [0x42u8; 32],
                500_000_000,
                [1362789046, 198753924, 1374417891, 1891631070, 885259180, 1856416501, 1663902088, 134005315, 722883861],
                [1518598002, 388382232, 1447513398, 1258375682, 1064131022, 1014585676, 1312003720, 911394593, 256145154],
                [67426166, 342997014, 1627042627, 817726376, 599683563, 762013764, 248816684, 917328035, 477690592],
                [566637303, 1855465734, 321051859, 1019967929, 32444206, 347544402, 2100431724, 2041575192, 538825575],
                "f732c6210629986ed3dc2213b979cb3c2e0fef01521bb7146c0b327d18f7af7967d31d20",
            ),
        ];
        for &(seed, value, exp_sk, exp_nk, exp_r, exp_c, exp_cbytes_hex) in cases {
            let note = make_deposit_note(seed, value);
            assert_eq!(to_u32s(&note.sk), exp_sk, "sk drift");
            assert_eq!(to_u32s(&note.nk), exp_nk, "nk drift");
            assert_eq!(to_u32s(&note.r), exp_r, "r drift");
            assert_eq!(to_u32s(&note.commitment), exp_c, "commitment drift");
            let got_hex: String = note.commitment_bytes.iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(got_hex, exp_cbytes_hex, "commitment_bytes drift");
            // make_witness_with_path must derive the identical (sk, nk, r)
            let w = make_witness_with_path(seed, value, 0, 0, [[Val::ZERO; DIGEST]; DEPTH], None);
            assert_eq!(to_u32s(&w.sk), exp_sk, "witness sk drift");
            assert_eq!(to_u32s(&w.nk), exp_nk, "witness nk drift");
            assert_eq!(to_u32s(&w.r), exp_r, "witness r drift");
        }
    }

    /// A-D7: `wasm_prove_t192` refuses `v_out > 0` without `pre_out` (returns -8) before proving.
    #[test]
    fn wasm_prove_refuses_change_without_pre_out() {
        let mut req = vec![0u8; 839];
        req[96..104].copy_from_slice(&10u64.to_le_bytes()); // v_in = 10
        req[104..112].copy_from_slice(&1u64.to_le_bytes()); // pub_amount = 1 -> v_out = 9 > 0
        req[112] = 0; // exit
        req[113] = 1; // mode
        let (mut out_ptr, mut out_len) = (0u32, 0u32);
        let rc = unsafe { wasm_prove_t192(req.as_ptr(), req.len(), &mut out_ptr, &mut out_len) };
        assert_eq!(rc, -8, "partial exit without pre_out must return -8");
        // Top-up (v_out = v_in + pub_amount > 0) without pre_out also returns -8.
        req[112] = 1;
        let rc2 = unsafe { wasm_prove_t192(req.as_ptr(), req.len(), &mut out_ptr, &mut out_len) };
        assert_eq!(rc2, -8, "top-up without pre_out must return -8");
    }

    /// A-D1: `build_domain_json` encodes version, suite, programIdHex, cluster, genesis, and exact `pool_dom_for`.
    #[test]
    fn build_domain_json_matches_pool_dom() {
        let j = build_domain_json();
        let dom = String::from_utf8(pool_stmt::pool_dom_for(
            pool_stmt::SecuritySuite::T192,
            &BUILD_PROGRAM_ID,
            BUILD_GENESIS,
        ))
        .unwrap();
        assert!(j.contains("\"version\":1"), "{j}");
        assert!(j.contains("\"suite\":\"T192\""), "{j}");
        assert!(j.contains(&format!("\"programIdHex\":\"{BUILD_PROGRAM_ID_HEX}\"")), "{j}");
        assert!(j.contains(&format!("\"cluster\":\"{BUILD_CLUSTER}\"")), "{j}");
        assert!(j.contains(&format!("\"domain\":\"{dom}\"")), "{j}");
    }
}
