//! M0 prototype verifier program. Op 0: run Plonky3's own `p3_uni_stark::verify` on a proof held in
//! account 0 (monolithic, for the total-CU measurement). Layout of account 0 data:
//!   u32 n_pub | n_pub x u64 LE canonical public values | postcard(Proof)
#![no_std]
extern crate alloc;
#[cfg(all(feature = "monolith", any(feature = "cluster-devnet", feature = "cluster-mainnet-beta")))]
compile_error!("the monolith feature must not ship off localnet");
use alloc::vec::Vec;
#[cfg(feature="querylab")]
mod lifecycle;
use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};

#[cfg(all(feature = "t128", not(any(feature = "salt8", feature = "digest8", feature = "blowup8", feature = "blowup9", feature = "salt10"))))]
#[cfg(feature = "monolith")]
use pool_stmt::t128 as tgt;
#[cfg(feature = "salt10")]
#[cfg(feature = "monolith")]
use pool_stmt::t128s10 as tgt;
#[cfg(feature = "t256b10")]
#[cfg(feature = "monolith")]
use pool_stmt::t256b10 as tgt;
#[cfg(feature = "salt8")]
#[cfg(feature = "monolith")]
use pool_stmt::t128s8 as tgt;
#[cfg(feature = "digest8")]
#[cfg(feature = "monolith")]
use pool_stmt::t128d8 as tgt;
#[cfg(feature = "blowup8")]
#[cfg(feature = "monolith")]
use pool_stmt::t128b8 as tgt;
#[cfg(feature = "blowup9")]
#[cfg(feature = "monolith")]
use pool_stmt::t128b9 as tgt;
#[cfg(feature = "t256")]
#[cfg(feature = "monolith")]
use pool_stmt::t256 as tgt;

pinocchio::program_entrypoint!(process);
pinocchio::nostd_panic_handler!();

#[cfg(all(target_os = "solana", not(feature = "labheap")))]
#[global_allocator]
static A: pinocchio::entrypoint::BumpAllocator = unsafe {
    pinocchio::entrypoint::BumpAllocator::new_unchecked(pinocchio::entrypoint::HEAP_START_ADDRESS as usize, 256 << 10)
};

/// Lab-only allocator (feature `labheap`): bump allocation that moves into a writable scratch account once
/// `set_scratch` is called, because the runtime caps the heap at 256 KB. Used only to measure the total CU of
/// the library's monolithic verifier; a deployable verifier is the streaming one. State lives in the first
/// 16 heap bytes (no writable statics on sBPF).
#[cfg(all(target_os = "solana", feature = "labheap"))]
mod lab {
    use core::alloc::{GlobalAlloc, Layout};
    const HEAP: usize = 0x300000000;
    pub struct LabAlloc;
    unsafe impl GlobalAlloc for LabAlloc {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            let st = HEAP as *mut usize;
            unsafe {
                if *st.add(1) == 0 {
                    *st = HEAP + 16;
                    *st.add(1) = HEAP + (256 << 10);
                }
                let p = (*st + l.align() - 1) & !(l.align() - 1);
                let e = p + l.size();
                if e > *st.add(1) {
                    return core::ptr::null_mut();
                }
                *st = e;
                p as *mut u8
            }
        }
        unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
    }
    pub unsafe fn set_scratch(ptr: *mut u8, len: usize) {
        let st = HEAP as *mut usize;
        unsafe {
            let _ = LabAlloc.alloc(Layout::from_size_align_unchecked(1, 1)); // initialise state
            *st = ptr as usize;
            *st.add(1) = ptr as usize + len;
        }
    }
    #[global_allocator]
    static A: LabAlloc = LabAlloc;
    /// bytes bumped so far in the scratch region
    pub fn used(base: usize) -> usize {
        unsafe { *(HEAP as *const usize) - base }
    }
}

/// `sol_remaining_compute_units` is not registered under the mainnet feature fixture (its gate id is absent),
/// so phases are marked with `sol_log_compute_units_` and the harness reads the remaining CU from the log.
#[cfg(target_os = "solana")]
#[cfg(feature = "monolith")]
fn cu_left() -> u64 {
    unsafe { pinocchio::syscalls::sol_log_compute_units_() };
    1
}
#[cfg(not(target_os = "solana"))]
#[cfg(feature = "monolith")]
fn cu_left() -> u64 { 0 }

fn log(s: &str) {
    #[cfg(target_os = "solana")]
    unsafe { pinocchio::syscalls::sol_log_(s.as_ptr(), s.len() as u64) };
    let _ = s;
}

#[cfg(feature = "monolith")]
mod monolith {
    use super::*;
#[inline(never)]
pub fn make_air() -> alloc::boxed::Box<tgt::Air> {
    alloc::boxed::Box::new(tgt::air())
}

/// FRI shape: default (arity 2^2, final 2^5) or, with feature `fri37`, arity 2^3 and final poly 2^7.
#[cfg(not(feature = "fri37"))]
const FRI: (usize, usize) = (tgt::LOG_ARITY, tgt::LOG_FINAL);
#[cfg(feature = "fri37")]
const FRI: (usize, usize) = (3, 7);

/// P3: the verifier config holds no RNG (VerifierRng panics on any draw).
pub fn make_config() -> alloc::boxed::Box<tgt::VerifierConfig> {
    alloc::boxed::Box::new(tgt::verifier_config(FRI.0, FRI.1))
}

pub(super) fn symbolic(air: &tgt::Air) -> usize {
    use p3_field::PrimeCharacteristicRing;
    use p3_air::BaseAir;
    let lay = p3_air::AirLayout { main_width: air.width(), num_public_values: air.num_public_values(), num_periodic_columns: air.num_periodic_columns(), ..Default::default() };
    p3_uni_stark::get_log_num_quotient_chunks_for_domain::<tgt::Val, _>(air, lay,
        p3_field::coset::TwoAdicMultiplicativeCoset::new(tgt::Val::ONE, tgt::HEIGHT.trailing_zeros() as usize).unwrap(), 1)
}
#[inline(never)]
pub(super) fn run_verify(config: &tgt::VerifierConfig, air: &tgt::Air, proof: &tgt::Proof, pis: &[tgt::Val]) -> Result<(), ()> {
    #[cfg(feature = "sparse")]
    {
        fn periodic(air: &tgt::Air, domain: p3_uni_stark::Domain<tgt::VerifierConfig>, z: tgt::Challenge) -> Vec<tgt::Challenge> {
            use p3_air::BaseAir;
            use p3_commit::PolynomialSpace;
            use p3_field::PrimeCharacteristicRing;
            assert_eq!(domain.first_point(), tgt::Val::ONE);
            pool_stmt::sparse::evaluate(&air.periodic_columns(), domain.size(), z)
        }
        p3_uni_stark::verify_with_periodic_evaluator(config, air, proof, pis, tgt::LOG_QUOTIENT_CHUNKS, periodic).map_err(|_| ())
    }
    #[cfg(not(feature = "sparse"))]
    p3_uni_stark::verify_with_log_quotient_chunks(config, air, proof, pis, tgt::LOG_QUOTIENT_CHUNKS).map_err(|_| ())
}
}

#[cfg(feature = "monolith")]
pub use monolith::{make_air, make_config};
#[cfg(feature = "monolith")]
use monolith::{symbolic, run_verify};

/// Opcodes the lifecycle handles (V7: 65 open_next_tree, 66 set_fee_destination; 67 hand_over_governance). None of them is a lab opcode
/// (0..=3 monolith, 20..=25 queries, 30..=37 setup, 64 lab relay): a lab build must reach the same handler.
pub(crate) fn lifecycle_op(op:u8)->bool {matches!(op,39..=43|45..=58|60..=63|65..=67)}
#[cfg(test)]
mod opcode_tests {
    #[test] fn lifecycle_and_lab_opcodes_are_disjoint() {
        for op in 0..=255u8 {
            let lab=matches!(op,0..=3|20..=25|30..=37|64);
            assert!(!(lab && super::lifecycle_op(op)),"opcode {op}");
        }
        assert!(super::lifecycle_op(65) && super::lifecycle_op(66) && !super::lifecycle_op(64) && !super::lifecycle_op(44) && !super::lifecycle_op(59));
    }
}
fn process(_pid: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    #[cfg(feature = "monolith")]
    use p3_field::PrimeCharacteristicRing;
    // Freeze 2 P4: lab-only CPI relay for the PG-1 rows (monolith builds only, never prod).
    #[cfg(feature="monolith")]
    if data.first()==Some(&64) {return lifecycle::lab_relay(_pid,accounts,data);}
    #[cfg(feature="querylab")]
    if data.first().is_some_and(|&op|lifecycle_op(op)) {return lifecycle::process(_pid,accounts,data);}
    #[cfg(feature = "querylab")]
    if matches!(data.first(),Some(30..=37)) {return setup_lab(_pid,accounts,data);}
    // Freeze 2 P1a: no-cache suites query with full Merkle paths.
    #[cfg(feature = "querylab")]
    if matches!(data.first(), Some(23)) { return query_full(_pid, accounts, data); }
    // Freeze 2 P1b: capped queries. Op 25 seals one cap tree, op 24 verifies a capped query.
    #[cfg(feature = "querylab")]
    if matches!(data.first(), Some(24 | 25)) { return query_cap(_pid, accounts, data); }

    #[cfg(feature = "monolith")]
    {
    #[cfg(all(target_os = "solana", feature = "labheap"))]
    {
        let sc = accounts.get(1).ok_or(ProgramError::NotEnoughAccountKeys)?;
        unsafe { lab::set_scratch(sc.data_ptr(), sc.data_len()) };
    }
    let op = *data.first().ok_or(ProgramError::InvalidInstructionData)?;
    if op == 4 {
        // Lab-only: measure CU of 1 Poseidon2 KoalaBear width-24 permutation.
        let mut state = [pool_stmt::t128::Val::ZERO; 24];
        state[0] = pool_stmt::t128::Val::from_u32(42);
        state[18] = pool_stmt::t128::Val::from_u32(16);
        pool_stmt::notetree::permute_kb24(&mut state);
        let acc = accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
        let mut d = acc.try_borrow_mut()?;
        let out = pool_stmt::notetree::encode_digest(&core::array::from_fn(|i| state[i]));
        d[..36].copy_from_slice(&out);
        return Ok(());
    }
    if op == 5 {
        // Lab-only: measure CU of 1 full depth-20 frontier_append (20 Poseidon2 permutations).
        let acc = accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
        let mut d = acc.try_borrow_mut()?;
        let mut frontier = [[0u8; 36]; pool_stmt::notetree::TREE_DEPTH];
        for i in 0..pool_stmt::notetree::TREE_DEPTH {
            frontier[i].copy_from_slice(&d[i * 36..(i + 1) * 36]);
        }
        let idx = u32::from_le_bytes(data[1..5].try_into().unwrap());
        let leaf: [u8; 36] = data[5..41].try_into().unwrap();
        let root = pool_stmt::notetree::frontier_append(&mut frontier, idx, &leaf).ok_or(ProgramError::InvalidInstructionData)?;
        for i in 0..pool_stmt::notetree::TREE_DEPTH {
            d[i * 36..(i + 1) * 36].copy_from_slice(&frontier[i]);
        }
        d[720..756].copy_from_slice(&root);
        return Ok(());
    }
    if op == 2 { log("probe: log ok");  let air = make_air(); log("probe: air ok"); let _cfg = make_config(); log("probe: config ok"); let _ = &air; return Ok(()); }
    if op == 1 {
        // symbolic quotient-degree analysis alone (verify() recomputes it from the AIR every call)
        let air = make_air();
        let c0 = cu_left();
        let l = symbolic(&air);
        let _ = (c0, cu_left());
        log(if l == 3 { "symbolic: log_chunks 3" } else { "symbolic: other" });
        return Ok(());
    }
    if op != 0 && op != 3 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let acc = accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
    let d = acc.try_borrow()?;
    let n = u32::from_le_bytes(d[0..4].try_into().unwrap()) as usize;
    let mut pis: Vec<tgt::Val> = Vec::with_capacity(n);
    for i in 0..n {
        let v = u64::from_le_bytes(d[4 + 8 * i..12 + 8 * i].try_into().unwrap());
        pis.push(tgt::Val::from_u64(v));
    }
    let c0 = cu_left();
    let payload = if op == 3 {
        pool_stmt::wire::decode(&d[4 + 8*n..], pool_stmt::wire::T128_FRI37_FRAME_BYTES + if cfg!(feature = "salt10") {1344} else {0}).map_err(|_| ProgramError::InvalidAccountData)?
    } else { &d[4 + 8*n..] };
    let proof: tgt::Proof = postcard::from_bytes(payload).map_err(|_| ProgramError::InvalidAccountData)?;
    let c1 = cu_left();
    let air = make_air();
    let config = make_config();
    let c2 = cu_left();
    let r = run_verify(&config, &air, &proof, &pis);
    let c3 = cu_left();
    let _ = (c0, c1, c2, c3);
    log(if r.is_ok() { "verify: ok" } else { "verify: REJECTED" });
    #[cfg(all(target_os = "solana", feature = "labheap"))]
    {
        let used = lab::used(accounts[1].data_ptr() as usize);
        let mut b = [0u8; 40];
        let mut n = used;
        let mut i = b.len();
        loop { i -= 1; b[i] = b'0' + (n % 10) as u8; n /= 10; if n == 0 { break; } }
        log("heap bytes allocated (bump, never freed):");
        log(core::str::from_utf8(&b[i..]).unwrap());
    }
    r.map_err(|_| ProgramError::Custom(1))

    }

    #[cfg(not(feature = "monolith"))]
    {
        let _ = (_pid, accounts);
        Err(ProgramError::InvalidInstructionData)
    }
}

/// Op 23, full-path query for a no-cache session (suites 3 and 4).
/// Accounts: session (writable), query buffer (read-only), payer (signer), instructions sysvar.
/// Data: 23 || q || input SHA256 || session bump || buffer bump || bytes.
/// The query payload is the buffer frame's payload followed by `bytes` (either part may be empty), so a client can
/// send a query in one large transaction or upload most of it first. The session must be attached, of a no-cache
/// suite, and in query mode 0 (unset) or 1 (full path); a success leaves mode 1. Refusals: Custom(23).
#[cfg(feature = "querylab")]
fn query_full(pid: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    if data.len()<36 {return Err(ProgramError::InvalidInstructionData);}
    let q=data[1] as usize;
    let session=accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
    let buffer=accounts.get(1).ok_or(ProgramError::NotEnoughAccountKeys)?;
    let payer=accounts.get(2).ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !session.is_writable() || unsafe {session.owner()} != pid {return Err(ProgramError::InvalidAccountData);}
    lifecycle::policy_with_bumps(pid,payer,&data[2..34],&[(session,3),(buffer,5)],&data[34..36])?;
    lifecycle::note_tx(pid,session,accounts)?;
    let bytes=&data[36..];
    let mut state=session.try_borrow_mut()?;
    if state.len()!=lifecycle::SESSION_BYTES {return Err(ProgramError::InvalidAccountData);}
    let mq=state[lifecycle::META_OFF+2];
    let slots=lifecycle::session_slots(&state);
    let mode=state[lifecycle::MODE_OFF];
    // Only no-cache suites are valid (cache_slots 0), so valid_suite also refuses a cached session.
    if state[lifecycle::META_OFF]!=1 || !lifecycle::valid_suite(state[lifecycle::META_OFF+1],mq,slots) || mode>1 {
        return Err(ProgramError::Custom(23));
    }
    let mq=mq as usize;
    if q>=mq {return Err(ProgramError::InvalidInstructionData);}
    let payload={
        let raw=buffer.try_borrow()?;
        // P1b: the buffer is STAKE_BYTES (it also holds the sealed caps); the query frame is its first QUERY_FRAME bytes.
        let frame=raw.get(..lifecycle::QUERY_FRAME).ok_or(ProgramError::InvalidAccountData)?;
        let prefix=pool_stmt::wire::decode(frame,lifecycle::QUERY_FRAME).map_err(|_|ProgramError::InvalidAccountData)?;
        let mut p=Vec::with_capacity(prefix.len()+bytes.len());
        p.extend_from_slice(prefix);p.extend_from_slice(bytes);
        p
    };
    state[lifecycle::MODE_OFF]=1;
    let (receipts, rest)=state.split_at_mut(lifecycle::RECEIPTS_BYTES);
    let setup_bytes=&rest[..pool_stmt::streaming::SETUP_FRAME_BYTES];
    let receipt: &mut [u8;32]=(&mut receipts[q*32..q*32+32]).try_into().unwrap();
    pool_stmt::streaming::accept_once(receipt,&payload,|| {
        let setup_payload=pool_stmt::wire::decode(setup_bytes,pool_stmt::streaming::SETUP_FRAME_BYTES)?;
        let setup:pool_stmt::streaming::Setup=pool_stmt::binwire::decode_setup(setup_payload).map_err(|_|"bad setup")?;
        if setup.num_queries()!=mq {return Err("query count");}
        let query:pool_stmt::streaming::Query=pool_stmt::packed::decode(&payload)?;
        setup.verify_query(q,&query)
    }).map_err(|_|ProgramError::Custom(20))
}

/// Freeze 2 P1b (DESIGN 4.2a). Accounts: session (writable), stake/query buffer (writable for op 25), payer (signer).
/// Data: op || x || input SHA-256 || session bump || buffer bump || bytes. Op 25: x = tree (0..5), bytes = that tree's
/// cap proof; the nodes go to buffer `8 + (tree * mq + q) * 32` and the tree's bit is set; the mode becomes capped (2).
/// Op 24: x = q, bytes = the capped query, checked against the five sealed nodes. Needs mode 2 and all five bits.
#[cfg(feature = "querylab")]
fn query_cap(pid: &Address, accounts: &[AccountView], data: &[u8]) -> ProgramResult {
    let op=data[0];
    if data.len()<36 {return Err(ProgramError::InvalidInstructionData);}
    let x=data[1] as usize;
    let session=accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
    let buffer=accounts.get(1).ok_or(ProgramError::NotEnoughAccountKeys)?;
    let payer=accounts.get(2).ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !session.is_writable() || unsafe {session.owner()} != pid {return Err(ProgramError::InvalidAccountData);}
    if op==25 && !buffer.is_writable() {return Err(ProgramError::InvalidAccountData);}
    lifecycle::policy_with_bumps(pid,payer,&data[2..34],&[(session,3),(buffer,5)],&data[34..36])?;
    lifecycle::note_tx(pid,session,accounts)?;
    let bytes=&data[36..];
    let mut state=session.try_borrow_mut()?;
    if state.len()!=lifecycle::SESSION_BYTES {return Err(ProgramError::InvalidAccountData);}
    let mq=state[lifecycle::META_OFF+2];
    let slots=lifecycle::session_slots(&state);
    let mode=state[lifecycle::MODE_OFF];
    let bits=state[lifecycle::CAP_BITS_OFF];
    // Seal: mode unset or capped. Capped query: mode capped. Both need an attached no-cache session.
    let mode_ok=if op==25 {mode==0 || mode==2} else {mode==2};
    if state[lifecycle::META_OFF]!=1 || !lifecycle::valid_suite(state[lifecycle::META_OFF+1],mq,slots) || !mode_ok {
        return Err(ProgramError::Custom(op as u32));
    }
    let mq=mq as usize;
    let (receipts, rest)=state.split_at_mut(lifecycle::RECEIPTS_BYTES);
    let setup=|| -> Result<pool_stmt::streaming::Setup,ProgramError> {
        let setup_payload=pool_stmt::wire::decode(&rest[..pool_stmt::streaming::SETUP_FRAME_BYTES],pool_stmt::streaming::SETUP_FRAME_BYTES).map_err(|_|ProgramError::InvalidAccountData)?;
        let setup:pool_stmt::streaming::Setup=pool_stmt::binwire::decode_setup(setup_payload).map_err(|_|ProgramError::InvalidAccountData)?;
        if setup.num_queries()!=mq {return Err(ProgramError::InvalidAccountData);}
        Ok(setup)
    };
    if op==25 {
        let tree=x;
        if tree>=5 || bytes.len()%32!=0 {return Err(ProgramError::InvalidInstructionData);}
        // A sealed tree is immutable (`seal-dup`).
        if bits>>tree&1==1 {return Err(ProgramError::Custom(25));}
        let hashes:Vec<[u8;32]>=bytes.chunks_exact(32).map(|h|h.try_into().unwrap()).collect();
        let nodes=setup()?.seal_cap(tree,pool_stmt::streaming::CAP_DEPTH,&hashes).map_err(|_|ProgramError::Custom(25))?;
        let mut buf=buffer.try_borrow_mut()?;
        if buf.len()<8+5*mq*32 {return Err(ProgramError::InvalidAccountData);}
        let region=&mut buf[8+tree*mq*32..8+(tree+1)*mq*32];
        for (dst,n) in region.chunks_exact_mut(32).zip(&nodes) {dst.copy_from_slice(n);}
        rest[lifecycle::CAP_BITS_OFF-lifecycle::RECEIPTS_BYTES]=bits|(1<<tree);
        rest[lifecycle::MODE_OFF-lifecycle::RECEIPTS_BYTES]=2;
        return Ok(());
    }
    let q=x;
    if q>=mq {return Err(ProgramError::InvalidInstructionData);}
    if bits!=0x1f {return Err(ProgramError::Custom(24));}
    let caps:[[u8;32];5]={
        let buf=buffer.try_borrow()?;
        if buf.len()<8+5*mq*32 {return Err(ProgramError::InvalidAccountData);}
        core::array::from_fn(|t|buf[8+(t*mq+q)*32..8+(t*mq+q+1)*32].try_into().unwrap())
    };
    let setup=setup()?;
    let receipt: &mut [u8;32]=(&mut receipts[q*32..q*32+32]).try_into().unwrap();
    pool_stmt::streaming::accept_once(receipt,bytes,|| {
        let query=pool_stmt::packed::decode(bytes)?;
        setup.verify_query_capped(q,&query,pool_stmt::streaming::CAP_DEPTH,&caps)
    }).map_err(|_|ProgramError::Custom(20))
}

#[cfg(feature="querylab")]
fn setup_lab(pid:&Address,accounts:&[AccountView],data:&[u8])->ProgramResult {
    let input=accounts.first().ok_or(ProgramError::NotEnoughAccountKeys)?;
    let progress=accounts.get(1).ok_or(ProgramError::NotEnoughAccountKeys)?;
    let output=accounts.get(2).ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !progress.is_writable() || !output.is_writable() || unsafe {progress.owner()}!=pid || unsafe {output.owner()}!=pid {return Err(ProgramError::InvalidAccountData);}
    // T21: accounts input, progress, output, payer (signer), session; data op || input SHA256.
    let payer=accounts.get(3).ok_or(ProgramError::NotEnoughAccountKeys)?;
    let session=accounts.get(4).ok_or(ProgramError::NotEnoughAccountKeys)?;
    lifecycle::policy(pid,payer,data.get(1..).unwrap_or(&[]),&[(input,0),(progress,1),(output,2),(session,3)])?;
    lifecycle::note_tx(pid,session,accounts)?;
    let min_queries={
        let s=session.try_borrow()?;
        if s.len()!=lifecycle::SESSION_BYTES {return Err(ProgramError::InvalidAccountData);}
        let mq=s[lifecycle::META_OFF+2] as usize;
        if !(mq==28 || mq==42) {return Err(ProgramError::InvalidAccountData);}
        mq
    };
    let wire=input.try_borrow()?;let mut state_bytes=progress.try_borrow_mut()?;
    let mut state=if state_bytes.iter().all(|&b|b==0) {pool_stmt::setup::Progress::empty()} else {
        pool_stmt::binwire::decode_progress(pool_stmt::wire::decode(&state_bytes,pool_stmt::setup::PROGRESS_BYTES).map_err(|_|ProgramError::InvalidAccountData)?).map_err(|_|ProgramError::InvalidAccountData)?
    };
    log("setup: advance");
    let pid_bytes: &[u8; 32] = pid.as_ref().try_into().map_err(|_| ProgramError::InvalidAccountData)?;
    let result=pool_stmt::setup::advance_with_queries_for(&mut state,&wire,data[0]-30,min_queries,pid_bytes).map_err(|_|ProgramError::Custom(30))?;
    log("setup: advanced");
    if let Some(setup)=result {
        let bytes=pool_stmt::binwire::encode_setup(&setup);
        log("setup: serialized");
        use pool_stmt::SolSha256;use p3_symmetric::CryptographicHasher;
        state.output_digest=SolSha256.hash_iter(bytes.iter().copied());
        let frame=pool_stmt::wire::encode(&bytes,pool_stmt::streaming::SETUP_FRAME_BYTES).map_err(|_|ProgramError::InvalidAccountData)?;
        let mut out=output.try_borrow_mut()?;
        if out.len()!=frame.len() {return Err(ProgramError::InvalidAccountData);}
        out.copy_from_slice(&frame);
    }
    let bytes=pool_stmt::binwire::encode_progress(&state);
    let frame=pool_stmt::wire::encode(&bytes,pool_stmt::setup::PROGRESS_BYTES).map_err(|_|ProgramError::InvalidAccountData)?;
    if state_bytes.len()!=frame.len() {return Err(ProgramError::InvalidAccountData);}
    state_bytes.copy_from_slice(&frame);Ok(())
}
