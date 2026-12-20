use super::*;
use crate::notes::pre_and_leaf;
use p3_field::PrimeField32;
use sha2::{Digest, Sha256};
use std::path::Path;

const ACCOUNT_VERSION: u8 = 1;
const POOL_BYTES: usize = 104;
const NOTETREE_BYTES: usize = 10_240;
const ROOT_RING_LEN: usize = 256;
const RING_OFF: usize = 64 + 20 * 36;
const NT_BUCKET_VERSION_OFF: usize = 10_000;
const NT_BUCKET_COUNTERS_OFF: usize = 10_008;
const NT_BUCKET_COUNTERS_END: usize = 10_008 + 16 * 8;

fn assert_bucket_counters_stay_zero(data: &[u8]) {
    assert_eq!(data[NT_BUCKET_VERSION_OFF], 0, "bucket version stays 0");
    assert!(
        data[NT_BUCKET_COUNTERS_OFF..NT_BUCKET_COUNTERS_END].iter().all(|b| *b == 0),
        "bucket counters stay 0"
    );
}
const FLOAT_BYTES: usize = 64;
const CONFIG_BYTES: usize = 256;
const CONFIG_VERSION: u8 = 2;
const CAP_TIMELOCK_SECS: i64 = 48 * 3600;
const RECEIPTS_BYTES: usize = 42 * 32;
const SETUP_FRAME_BYTES: usize = pool_stmt::streaming::SETUP_FRAME_BYTES;
const SETUP_END: usize = RECEIPTS_BYTES + SETUP_FRAME_BYTES;
const SLOT_END: usize = SETUP_END + 8;
const META_OFF: usize = SLOT_END;
const META_BYTES: usize = 168;
const SESSION_BYTES: usize = META_OFF + META_BYTES + 48;
const TX_COUNT_OFF: usize = META_OFF + META_BYTES;
const LATE_ATTACH_OFF: usize = TX_COUNT_OFF + 2;
const CAP_BITS_OFF: usize = TX_COUNT_OFF + 3;
/// P1b: the stake/query buffer also holds the sealed caps (`8 + 5 * 42 * 32`).
const STAKE_BYTES: usize = 8 + 5 * 42 * 32;
/// P1b: the capped T192 signature cap; relayed sessions are born capped (mode 2).
const CAP_CAPPED_T192: u64 = 96;
// Freeze 2 P2 session tail: +3 cap bits, +4 mode, +5..+7 deadline (u16), +7 layout version.
const MODE_OFF: usize = TX_COUNT_OFF + 4;
const DEADLINE_TAIL_OFF: usize = TX_COUNT_OFF + 5;
const LAYOUT_OFF: usize = TX_COUNT_OFF + 7;
const CACHE_BYTES_T192: usize = pool_stmt::streaming::CACHE_BYTES_T192;
const CACHE_BYTES_T128: usize = pool_stmt::streaming::CACHE_BYTES_T128;

fn hash(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}

/// P3a: a declared spend must move something (G_ZERO_SPEND). Sessions that are never attached declare a direct
/// exit of exactly the 0.0001 SOL Config fee.
const FEE_ONLY_DIRECT: u64 = 100_000;
fn declare_session(
    mut ix: Instruction,
    role: u8,
    root: &[u8; 36],
    sign: u8,
    recipient: &Pubkey,
    amount: u64,
    pool: Pubkey,
    notetree: Pubkey,
    nfhash: &[u8; 32],
) -> Instruction {
    if role == 3 {
        ix.data.extend_from_slice(root);
        ix.data.push(sign);
        ix.data.extend_from_slice(recipient.as_ref());
        ix.data.extend_from_slice(&amount.to_le_bytes());
        ix.data.extend_from_slice(nfhash);
        ix.accounts.push(AccountMeta::new_readonly(pool, false));
        ix.accounts.push(AccountMeta::new_readonly(notetree, false));
        let nf = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), nfhash], &program()).0;
        ix.accounts.push(AccountMeta::new_readonly(nf, false));
    }
    ix
}
fn rd_u16(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}
fn rd_u32(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
fn wr_u32(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_le_bytes());
}
fn wr_u64(b: &mut [u8], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}
fn rd_u64(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}

/// Same ring walk as `notetree_contains_root`.
fn ring_has(nt: &[u8], root: &[u8]) -> bool {
    let head = rd_u32(nt, 8) as usize;
    let n = (rd_u32(nt, 12) as usize).min(ROOT_RING_LEN);
    (0..n).any(|i| {
        let slot = (head + ROOT_RING_LEN - i) % ROOT_RING_LEN;
        &nt[RING_OFF + slot * 36..RING_OFF + (slot + 1) * 36] == root
    })
}

/// Advance the note-tree ring the way op 55 does, without invoking the program.
fn advance_ring(nt: &mut [u8], n: u32, tag: u8) {
    let mut frontier = [[0u8; 36]; 20];
    for i in 0..20 {
        frontier[i].copy_from_slice(&nt[64 + i * 36..64 + (i + 1) * 36]);
    }
    let mut next = rd_u32(nt, 4);
    let mut head = rd_u32(nt, 8);
    let mut count = rd_u32(nt, 12);
    for i in 0..n {
        let mut pre = [0u8; 36];
        pre[0..4].copy_from_slice(&i.to_le_bytes());
        pre[5] = tag;
        let cm = pool_stmt::notetree::commit_note_bytes(&pre, 10_000_000).expect("ring filler");
        let new_root = pool_stmt::notetree::frontier_append(&mut frontier, next, &cm).expect("ring filler");
        for d in 0..20 {
            let off = 64 + d * 36;
            nt[off..off + 36].copy_from_slice(&frontier[d]);
        }
        head = (head + 1) % (ROOT_RING_LEN as u32);
        next += 1;
        count = count.saturating_add(1);
        let off = RING_OFF + head as usize * 36;
        nt[off..off + 36].copy_from_slice(&new_root);
        wr_u32(nt, 4, next);
        wr_u32(nt, 8, head);
        wr_u32(nt, 12, count);
    }
}
fn rd_i64(b: &[u8], o: usize) -> i64 {
    i64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}

fn prepared(ix: &Instruction) -> Instruction {
    let mut ix = ix.clone();
    crate::attach_sysvar(&mut ix);
    ix
}
/// P4 PG-1: the lab-only relay (op 64, monolith builds) CPIs each inner instruction into the program,
/// as a wrapper program would. The inner instructions share one account list.
fn relay_ix(inner: &[Instruction]) -> Instruction {
    let first = prepared(&inner[0]);
    let mut d = vec![64u8];
    for ix in inner {
        let ix = prepared(ix);
        assert_eq!(ix.accounts, first.accounts, "relay inner accounts");
        d.push(ix.accounts.len() as u8);
        d.extend((ix.data.len() as u16).to_le_bytes());
        d.extend(&ix.data);
    }
    // The callee (this program) has to be among the caller's accounts; the inner instructions do not see it.
    let mut metas = first.accounts.clone();
    metas.push(AccountMeta::new_readonly(program(), false));
    Instruction::new_with_bytes(program(), &d, metas)
}
/// The session's signature count: the header slot before full size, the tail slot after.
fn session_txc(s: &[(Pubkey, Account)], session: &Pubkey) -> u16 {
    let d = &s.iter().find(|(k, _)| k == session).expect("session").1.data;
    rd_u16(d, if d.len() >= SESSION_BYTES { TX_COUNT_OFF } else { 94 })
}
/// Run `ix` on a copy of the accounts it names and return them with the results applied.
fn after(m: &Mollusk, store: &[(Pubkey, Account)], ix: &Instruction, row: &str) -> Vec<(Pubkey, Account)> {
    let sub = subset(store, ix);
    let r = exec(m, ix, &sub);
    assert!(r.raw_result.is_ok(), "lifecycle {row}: {:?}", r.raw_result);
    sub.into_iter().map(|(k, a)| (k, r.get_account(&k).cloned().unwrap_or(a))).collect()
}
/// reviewer F3 option (b): ops 40 and 41 pin only the session (a[5]) and the stake (a[7]). Junk in the unused role
/// slots a[2], a[3], a[4], a[6] changes nothing: same result, same return data, same end state of every other
/// account, and the junk account itself untouched. A wrong session or stake is still check 5.
fn unused_role_rows(m: &Mollusk, s: &[(Pubkey, Account)], ix: &Instruction, label: &str) {
    let base_acc = subset(s, ix);
    let r0 = exec(m, ix, &base_acc);
    assert!(r0.raw_result.is_ok(), "f3b {label} baseline: {:?}", r0.raw_result);
    let key = |t: &[u8]| Pubkey::new_from_array(solana_sha256(t));
    // Another session's real role accounts: program-owned accounts at a second payer's PDAs for this digest.
    let other_payer = key(b"f3b-other-payer");
    let digest = &ix.data[1..33];
    let other = |role: &[u8]| Pubkey::find_program_address(&[b"r4", other_payer.as_ref(), digest, role], &program()).0;
    let roles: [&[u8]; 6] = [b"input", b"progress", b"output", b"session", b"cache", b"query"];
    let session_data = s.iter().find(|(x, _)| *x == ix.accounts[5].pubkey).unwrap().1.data.clone();
    let mut junk: Vec<(&str, Pubkey, Option<Account>, bool)> = vec![
        ("random-key", key(b"f3b-random"), None, true),
        ("random-readonly", key(b"f3b-random-ro"), None, false),
        ("system-with-lamports", key(b"f3b-rich"), Some(Account { lamports: 7_000_000_000, ..acct(vec![], Pubkey::default()) }), true),
        ("dup-pool", ix.accounts[0].pubkey, None, true),
        ("dup-session", ix.accounts[5].pubkey, None, true),
        ("dup-nullifier", ix.accounts[8].pubkey, None, true),
        ("dup-recipient", ix.accounts[9].pubkey, None, true),
        ("instructions-sysvar", crate::ix_sysvar(), None, false),
    ];
    for (i, r) in roles.iter().enumerate() {
        let data = if i == 3 { session_data.clone() } else { vec![7u8; 64] };
        junk.push(("other-session", other(r), Some(Account { lamports: 3_000_000, ..acct(data, program()) }), true));
    }
    let mut rows = 0;
    for slot in [2usize, 3, 4, 6] {
        for (name, k, acc, writable) in &junk {
            let mut jx = ix.clone();
            jx.accounts[slot] = if *writable { AccountMeta::new(*k, false) } else { AccountMeta::new_readonly(*k, false) };
            let mut st = s.to_vec();
            if let Some(a) = acc { st.retain(|(x, _)| x != k); st.push((*k, a.clone())); }
            let input = subset(&st, &jx);
            let r = exec(m, &jx, &input);
            assert!(r.raw_result.is_ok(), "f3b {label} slot {slot} {name}: {:?}", r.raw_result);
            assert_eq!(r.return_data, r0.return_data, "f3b {label} slot {slot} {name}: return data");
            for (bk, _) in &base_acc {
                if ix.accounts[2..7].iter().any(|mm| mm.pubkey == *bk) && *bk != ix.accounts[5].pubkey { continue; }
                assert_eq!(r.get_account(bk), r0.get_account(bk), "f3b {label} slot {slot} {name}: end state of {bk}");
            }
            if !base_acc.iter().any(|(x, _)| x == k) && *k != crate::ix_sysvar() {
                let before = input.iter().find(|(x, _)| x == k).unwrap().1.clone();
                assert_eq!(r.get_account(k), Some(&before), "f3b {label} slot {slot} {name}: junk account changed");
            }
            rows += 1;
        }
    }
    // The pinned roles still fail check 5: a random key, another of the payer's PDAs, another session's real account.
    for (slot, alt) in [(5usize, 6usize), (7, 6)] {
        for (_name, k) in [("random", key(b"f3b-pin-random")), ("own-other-role", ix.accounts[alt].pubkey), ("other-session", other(roles[slot - 2]))] {
            let mut wx = ix.clone();
            wx.accounts[slot].pubkey = k;
            control(m, &subset(s, &wx), &wx, 5);
            rows += 1;
        }
    }
    println!("LIFECYCLE f3b {label} unused-role rows: {rows} PASS (slots 2,3,4,6 x {} junk kinds; session and stake pins check 5)", junk.len());
}
fn solana_sha256(t: &[u8]) -> [u8; 32] { Sha256::digest(t).into() }
fn exec(m: &Mollusk, ix: &Instruction, accounts: &[(Pubkey, Account)]) -> mollusk_svm::result::InstructionResult {
    m.process_instruction(&prepared(ix), accounts)
}
/// P1a op 23: full-path query. Accounts session (w), query buffer (ro), payer; data 23 || q || digest || bumps || tail.
fn full_query_ix(q: u8, digest: &[u8], keys: &[Pubkey], bumps: &[u8], signer: Pubkey, signs: bool, tail: &[u8]) -> Instruction {
    let mut d = vec![23, q];
    d.extend(digest);
    d.extend([bumps[3], bumps[5]]);
    d.extend(tail);
    Instruction::new_with_bytes(
        program(),
        &d,
        vec![AccountMeta::new(keys[3], false), AccountMeta::new_readonly(keys[5], false), AccountMeta::new_readonly(signer, signs)],
    )
}
/// P1b op 25 (seal tree `t`) and op 24 (capped query `q`): accounts session, buffer, payer (DESIGN 4.2a).
fn cap_ix(op: u8, x: u8, digest: &[u8], keys: &[Pubkey], bumps: &[u8], signer: Pubkey, signs: bool, bytes: &[u8]) -> Instruction {
    let mut d = vec![op, x];
    d.extend(digest);
    d.extend([bumps[3], bumps[5]]);
    d.extend(bytes);
    let buffer = if op == 25 { AccountMeta::new(keys[5], false) } else { AccountMeta::new_readonly(keys[5], false) };
    Instruction::new_with_bytes(program(), &d, vec![AccountMeta::new(keys[3], false), buffer, AccountMeta::new_readonly(signer, signs)])
}
/// The bundle directory that holds `full/`, `cap/` and `capped/`.
fn bundle_base(full_dir: &str) -> &str { full_dir.strip_suffix("/full").expect("query dir ends in /full") }
fn session_mode(store: &[(Pubkey, Account)], session: &Pubkey) -> u8 {
    store.iter().find(|(k, _)| k == session).expect("session").1.data[MODE_OFF]
}
fn exec_tx(m: &Mollusk, ixs: &[Instruction], accounts: &[(Pubkey, Account)]) -> mollusk_svm::result::types::TransactionResult {
    let owned: Vec<Instruction> = ixs.iter().map(prepared).collect();
    m.process_transaction_instructions(&owned, accounts, None)
}
fn invoke(m: &Mollusk, accounts: &mut Vec<(Pubkey, Account)>, ix: &Instruction, label: &str) -> u64 {
    let ix = prepared(ix);
    let r = m.process_instruction(&ix, accounts);
    println!("LIFECYCLE {label}: {:?} CU {} heap 262144", r.raw_result, r.compute_units_consumed);
    assert!(r.raw_result.is_ok(), "lifecycle {label}: {:?}", r.raw_result);
    pause_shadow(m, accounts, &ix, &r, label);
    fee_shadow(m, accounts, &ix, &r, label);
    tree_shadow(m, accounts, &ix, &r, label);
    for (k, acc) in accounts {
        if let Some(updated) = r.get_account(k) {
            *acc = updated.clone();
        }
    }
    r.compute_units_consumed
}

// ---- V7 B2 (DESIGN-V7 3.2, T2.3; owner 12-10 scope): the pause shadow. Every instruction that lands through `invoke`
// (and the main payout) runs a second time on a copy whose Config is paused (byte 180 = 1, as op 57 writes it). The
// pause must close only the entrance: an op 53 that admits value (tracked rises) and a top-up session birth (op 43
// session role, sign 1, session not yet created) are refused with G_PAUSED (Custom 196). Everything else (every exit,
// refund, append, reclaim, close, grow, proof step, float top-up and governance op) must give the same result, the
// same CU, the same return data and the same end state of every account (Config: same bytes outside byte 180).
pub const PAUSED_OFF: usize = 180;
pub const G_PAUSED: u32 = 96;
pub const G_PAUSE_REFUSED: u32 = 97;
pub const PAUSE_REFUSED_BIT: u8 = 4;
static SHADOW_SAME: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static SHADOW_DEPOSIT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static SHADOW_TOPUP: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static SHADOW_TOPUP_PAY: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static SHADOW_OPS: std::sync::Mutex<std::collections::BTreeMap<u8, usize>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
static SHADOW_PAYOUTS: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
fn config_pda() -> Pubkey { Pubkey::find_program_address(&[b"config-r4"], &program()).0 }
/// The op bytes of `ix`: its own, or each inner instruction's under the lab relay (op 64).
fn inner_ops(ix: &Instruction) -> Vec<Vec<u8>> {
    if ix.data.first() != Some(&64) { return vec![ix.data.clone()]; }
    let (mut v, mut at) = (vec![], 1usize);
    while at + 3 <= ix.data.len() {
        let n = u16::from_le_bytes([ix.data[at + 1], ix.data[at + 2]]) as usize;
        v.push(ix.data[at + 3..at + 3 + n].to_vec());
        at += 3 + n;
    }
    v
}
/// A copy of `store` with Config's paused byte set to `b` (op 57 writes 1, op 58 writes 0).
fn v7_paused(store: &[(Pubkey, Account)], b: u8) -> Vec<(Pubkey, Account)> {
    let mut c = store.to_vec();
    let cfg = config_pda();
    c.iter_mut().find(|(k, _)| *k == cfg).expect("config in store").1.data[PAUSED_OFF] = b;
    c
}
fn pause_shadow(m: &Mollusk, before: &[(Pubkey, Account)], ix: &Instruction, r: &mollusk_svm::result::InstructionResult, label: &str) {
    let cfg = config_pda();
    if !ix.accounts.iter().any(|a| a.pubkey == cfg) { return; }
    let Some((_, c0)) = before.iter().find(|(k, _)| *k == cfg) else { return };
    if c0.owner != program() || c0.data.len() != 256 || c0.data[180..256].iter().any(|&b| b != 0) { return; }
    let ops = inner_ops(ix);
    // The pause ops write the byte this shadow sets; init (47) creates Config. Their own rows test them.
    if ops.iter().any(|o| matches!(o.first(), Some(47 | 57 | 58))) { return; }
    let pool = Pubkey::find_program_address(&[b"pool-r4"], &program()).0;
    let tracked = |a: Option<&Account>| a.filter(|a| a.data.len() == POOL_BYTES).map(|a| rd_u64(&a.data, 92)).unwrap_or(0);
    let admits = ops.iter().any(|o| o.first() == Some(&53))
        && tracked(r.get_account(&pool)) > tracked(before.iter().find(|(k, _)| *k == pool).map(|x| &x.1));
    let session_new = |k: &Pubkey| before.iter().find(|(x, _)| x == k).map_or(true, |(_, a)| a.owner != program());
    let topup_birth = ops.iter().any(|o| o.len() == 145 && o[0] == 43 && o[33] == 3 && o[72] == 1) && session_new(&ix.accounts[2].pubkey);
    // A top-up payout (op 41 on a session that declared sign 1), born before the pause. While paused it lands, moves
    // nothing, and records PAUSE_REFUSED_BIT in the session (checked below).
    let topup_pay = ix.data.len() == 65 && ix.data[0] == 41 && ix.accounts.len() >= 14
        && before.iter().find(|(k, _)| *k == ix.accounts[5].pubkey).is_some_and(|(_, a)| a.owner == program() && a.data.len() == SESSION_BYTES && a.data[META_OFF + 3] == 1);
    // V7-B2-L1: a retry on a top-up this session already paid (its nullifier: status 2, naming it) is the unpaused
    // idempotent Ok while paused too, with no record: same result, return data and end state (CU may differ).
    let paid_here = topup_pay && before.iter().find(|(k, _)| *k == ix.accounts[8].pubkey)
        .is_some_and(|(_, a)| a.owner == program() && a.data.len() == 33 && a.data[0] == 2 && a.data[1..] == ix.accounts[5].pubkey.to_bytes());
    let topup_pay = topup_pay && !paid_here;
    let p = v7_paused(before, 1);
    let rp = m.process_instruction(ix, &p);
    if topup_pay {
        assert_eq!(format!("{:?}", rp.raw_result), "Ok(())", "v7 pause shadow {label}: paused top-up payout should record, not fail");
        let sess = ix.accounts[5].pubkey;
        for (k, a0) in before {
            let y = rp.get_account(k).unwrap_or(a0);
            if *k == sess {
                // The landed transaction's signatures are counted (TX_COUNT_OFF, as for every landed op 39-42); besides
                // that, the session only gains the pause bit.
                let mut want = a0.data.clone();
                want[LATE_ATTACH_OFF] |= PAUSE_REFUSED_BIT;
                assert!(rd_u16(&y.data, TX_COUNT_OFF) >= rd_u16(&a0.data, TX_COUNT_OFF), "v7 pause shadow {label}: tx count went down");
                want[TX_COUNT_OFF..TX_COUNT_OFF + 2].copy_from_slice(&y.data[TX_COUNT_OFF..TX_COUNT_OFF + 2]);
                assert_eq!((y.lamports, y.owner, &y.data), (a0.lamports, a0.owner, &want), "v7 pause shadow {label}: session must only gain the pause bit");
            } else if *k == cfg {
                let mut want = a0.data.clone();
                want[PAUSED_OFF] = 1;
                assert_eq!((y.lamports, &y.data), (a0.lamports, &want), "v7 pause shadow {label}: config changed");
            } else {
                assert_eq!(y, a0, "v7 pause shadow {label}: paused top-up payout changed {k}");
            }
        }
        SHADOW_TOPUP_PAY.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return;
    }
    if admits || topup_birth {
        assert_eq!(format!("{:?}", rp.raw_result), format!("Err(Custom({}))", 100 + G_PAUSED), "v7 pause shadow {label}: entry not refused");
        let n = if admits { &SHADOW_DEPOSIT } else { &SHADOW_TOPUP };
        n.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        return;
    }
    assert_eq!(format!("{:?}", rp.raw_result), format!("{:?}", r.raw_result), "v7 pause shadow {label}: result changed");
    if !paid_here { assert_eq!(rp.compute_units_consumed, r.compute_units_consumed, "v7 pause shadow {label}: CU changed"); }
    assert_eq!(rp.return_data, r.return_data, "v7 pause shadow {label}: return data changed");
    for (k, a0) in before {
        let (x, y) = (r.get_account(k).unwrap_or(a0), rp.get_account(k).unwrap_or(a0));
        if *k == cfg {
            let (mut xd, yd) = (x.data.clone(), &y.data);
            xd[PAUSED_OFF] = 1;
            assert_eq!((x.lamports, x.owner, &xd), (y.lamports, y.owner, yd), "v7 pause shadow {label}: config changed");
        } else {
            assert_eq!(x, y, "v7 pause shadow {label}: end state of {k}");
        }
    }
    SHADOW_SAME.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    for o in &ops { *SHADOW_OPS.lock().unwrap().entry(o[0]).or_default() += 1; }
    if ops.iter().any(|o| o.first() == Some(&41)) { SHADOW_PAYOUTS.lock().unwrap().push(label.to_string()); }
}
pub fn pause_shadow_summary() -> String {
    use std::sync::atomic::Ordering::Relaxed;
    format!("V7 PAUSE SHADOW: {} rows identical while paused (by op: {:?}); refused with {}: {} admitting deposits, {} top-up births; {} top-up payouts recorded as pause-refused (nothing moved); exit payouts identical while paused: {}",
        SHADOW_SAME.load(Relaxed), SHADOW_OPS.lock().unwrap(), 100 + G_PAUSED, SHADOW_DEPOSIT.load(Relaxed), SHADOW_TOPUP.load(Relaxed), SHADOW_TOPUP_PAY.load(Relaxed), SHADOW_PAYOUTS.lock().unwrap().join(", "))
}

// ---- V7 r2 fix (reviewer V7R2-A-1, V7A-1): the tree shadow. Every op 40/41 (slot 12), op 53 (slot 2) and op 55/56 (slot 2,
// plus the trailing tree slot while Pool.active != 0) that lands through `invoke` runs again with that note-tree slot
// replaced by a program-owned byte copy of the same tree at another address. The program must refuse it with
// Custom(161) (check_notetree / check_tree address pins). Without it, dropping op 55's trailing check_tree or
// check_notetree's address check passed the gate.
static TREE_SHADOW: std::sync::Mutex<std::collections::BTreeMap<String, usize>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
fn tree_shadow(m: &Mollusk, before: &[(Pubkey, Account)], ix: &Instruction, r: &mollusk_svm::result::InstructionResult, label: &str) {
    if !r.raw_result.is_ok() { return; }
    let op = ix.data[0];
    let slots: Vec<usize> = match op {
        40 | 41 if ix.accounts.len() > 12 => vec![12],
        53 => vec![2],
        55 | 56 => {
            let n = ix.accounts.len();
            let active = before.iter().find(|(k, _)| *k == ix.accounts[1].pubkey).map(|(_, a)| u32::from_le_bytes(a.data[100..104].try_into().unwrap())).unwrap_or(0);
            if active != 0 { vec![2, n - 1] } else { vec![2] }
        }
        _ => return,
    };
    for i in slots {
        let key = ix.accounts[i].pubkey;
        let Some((_, t)) = before.iter().find(|(k, _)| *k == key) else { continue };
        let tid = u32::from_le_bytes(t.data[20..24].try_into().unwrap());
        let fake = Pubkey::new_unique();
        let mut st = before.to_vec();
        st.push((fake, t.clone()));
        let mut x = ix.clone();
        x.accounts[i].pubkey = fake;
        let rf = m.process_instruction(&x, &st);
        let got = format!("{:?}", rf.raw_result);
        *TREE_SHADOW.lock().unwrap().entry(format!("op{op}-slot{i}-tree{}", if tid == 0 { "0" } else { "k" })).or_default() += 1;
        assert_eq!(got, "Err(Custom(161))", "look-alike tree shadow op {op} slot {i} tree {tid} ({label})");
    }
}
pub fn tree_shadow_summary() -> String { format!("V7R2 TREE SHADOW: {:?}", TREE_SHADOW.lock().unwrap()) }

// ---- V7 7.7 (owner 12-11, fees to the rent wallet): the fee shadow. Every op 41 that pays (its nullifier goes to 2) and
// every op 55 that lands through `invoke` runs again on a copy whose Config names a fee wallet (bytes 181..213), with
// that wallet passed: op 41 as a[14], op 55 in the fee-sink slot instead of the Float. It must give the same result
// and return data, and the same end state of every account except: the Float keeps its lamports and contributions
// counter, and the wallet gains exactly what the Float gained in the legacy run. Then the refusals (wrong wallet, no
// wallet, a read-only wallet, a wallet passed while none is set) and op 41's fallback to the Float (a wallet under
// its rent minimum gets nothing and blocks nothing).
pub const FEE_DEST_OFF: usize = 181;
pub const PENDING_GOV_OFF: usize = 213;
const G_GOV_DEST: u32 = 103;
pub const G_FEE_DEST: u32 = 98;
pub const G_BAD_FLOAT: u32 = 47;
const FLOAT_CONTRIB: usize = 17;
static FEE_ROWS: std::sync::Mutex<std::collections::BTreeMap<String, usize>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
static FEE_CU: std::sync::Mutex<std::collections::BTreeMap<u8, (i64, i64)>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
fn fee_row(k: &str) { *FEE_ROWS.lock().unwrap().entry(k.to_string()).or_default() += 1; }
fn float_pda_key() -> Pubkey { Pubkey::find_program_address(&[b"float-r4"], &program()).0 }
/// A copy of `store` whose Config names `w` as the fee wallet (zero = none).
fn with_fee_dest(store: &[(Pubkey, Account)], w: &Pubkey) -> Vec<(Pubkey, Account)> {
    let mut c = store.to_vec();
    let cfg = config_pda();
    c.iter_mut().find(|(k, _)| *k == cfg).expect("config in store").1.data[FEE_DEST_OFF..FEE_DEST_OFF + 32].copy_from_slice(w.as_ref());
    c
}
/// `ix` with the fee wallet `w` in place: op 41 adds it as a[14] (before the trailing instructions sysvar); op 55
/// puts it in the fee-sink slot (a[4] self-paid, a[5] relayed).
fn fee_ix(ix: &Instruction, w: Pubkey, writable: bool) -> Instruction {
    let meta = if writable { AccountMeta::new(w, false) } else { AccountMeta::new_readonly(w, false) };
    let mut x = ix.clone();
    if ix.data[0] == 41 { x.accounts.insert(14, meta); } else { let i = if matches!(ix.accounts.len(), 7 | 8) { 4 } else { 5 }; x.accounts[i] = meta; }
    x
}
fn fee_shadow(m: &Mollusk, before: &[(Pubkey, Account)], ix: &Instruction, r: &mollusk_svm::result::InstructionResult, label: &str) {
    if !r.raw_result.is_ok() { return; }
    let op = ix.data[0];
    let cfg = config_pda();
    let float = float_pda_key();
    let Some((_, c0)) = before.iter().find(|(k, _)| *k == cfg) else { return };
    if c0.data.len() != 256 || c0.data[FEE_DEST_OFF..FEE_DEST_OFF + 32].iter().any(|&b| b != 0) || c0.data[PAUSED_OFF] != 0 { return; }
    let paid = |res: &mollusk_svm::result::InstructionResult| {
        let n = ix.accounts[8].pubkey;
        let was = before.iter().find(|(k, _)| *k == n).is_some_and(|(_, a)| a.owner == program() && a.data.len() == 33 && a.data[0] == 2);
        !was && res.get_account(&n).is_some_and(|a| a.data.len() == 33 && a.data[0] == 2)
    };
    match op {
        41 if ix.data.len() == 65 && ix.accounts.len() == 15 && paid(r) => {}
        55 if matches!(ix.accounts.len(), 7 | 9) => {}
        _ => return,
    }
    let fl = |res: &mollusk_svm::result::InstructionResult| res.get_account(&float).cloned().unwrap_or_else(|| before.iter().find(|(k, _)| *k == float).unwrap().1.clone());
    let f0 = before.iter().find(|(k, _)| *k == float).unwrap().1.clone();
    let f1 = fl(r);
    let gain = f1.lamports - f0.lamports;
    assert_eq!(rd_u64(&f1.data, FLOAT_CONTRIB) - rd_u64(&f0.data, FLOAT_CONTRIB), gain, "v7 fee shadow {label}: legacy float gain is all counted");
    let w = Pubkey::new_from_array(solana_sha256(b"v7-fee-wallet"));
    let w0 = 2_000_000_000u64;
    let mut st = with_fee_dest(before, &w);
    st.push((w, Account { lamports: w0, ..acct(vec![], Pubkey::default()) }));
    let wix = fee_ix(ix, w, true);
    let rw = m.process_instruction(&wix, &st);
    assert_eq!(format!("{:?}", rw.raw_result), "Ok(())", "v7 fee shadow {label}: wallet route");
    assert_eq!(rw.return_data, r.return_data, "v7 fee shadow {label}: return data");
    for (k, a0) in before {
        let (x, y) = (r.get_account(k).unwrap_or(a0), rw.get_account(k).unwrap_or(a0));
        if *k == float {
            assert_eq!(y.lamports, x.lamports - gain, "v7 fee shadow {label}: float lamports");
            let mut want = x.data.clone();
            want[FLOAT_CONTRIB..FLOAT_CONTRIB + 8].copy_from_slice(&f0.data[FLOAT_CONTRIB..FLOAT_CONTRIB + 8]);
            assert_eq!(y.data, want, "v7 fee shadow {label}: float data");
        } else if *k == cfg {
            let mut want = x.data.clone();
            want[FEE_DEST_OFF..FEE_DEST_OFF + 32].copy_from_slice(w.as_ref());
            assert_eq!((y.lamports, &y.data), (x.lamports, &want), "v7 fee shadow {label}: config");
        } else {
            assert_eq!(x, y, "v7 fee shadow {label}: end state of {k}");
        }
    }
    assert_eq!(rw.get_account(&w).unwrap().lamports, w0 + gain, "v7 fee shadow {label}: wallet gain");
    {
        let d = rw.compute_units_consumed as i64 - r.compute_units_consumed as i64;
        let mut g = FEE_CU.lock().unwrap();
        let e = g.entry(op).or_insert((i64::MAX, i64::MIN));
        *e = (e.0.min(d), e.1.max(d));
    }
    fee_row(&format!("op{op}-wallet"));
    let custom = format!("Err(Custom({}))", 100 + G_FEE_DEST);
    // Refusals: another wallet (also the Float itself for op 55), no wallet while one is set, a wallet while none is.
    let other = Pubkey::new_from_array(solana_sha256(b"v7-fee-other"));
    let mut so = st.clone();
    so.push((other, Account { lamports: w0, ..acct(vec![], Pubkey::default()) }));
    let refuse = |s: &[(Pubkey, Account)], x: &Instruction, what: &str| {
        let rr = m.process_instruction(x, s);
        assert_eq!(format!("{:?}", rr.raw_result), custom, "v7 fee shadow {label}: {what}");
        fee_row(&format!("op{op}-{what}"));
    };
    refuse(&so, &fee_ix(ix, other, true), "wrong-wallet");
    refuse(&st, &fee_ix(ix, w, false), "wallet-readonly");
    if op == 41 {
        refuse(&st, ix, "wallet-missing");
        let mut unset = before.to_vec();
        unset.push((w, Account { lamports: w0, ..acct(vec![], Pubkey::default()) }));
        refuse(&unset, &fee_ix(ix, w, true), "wallet-unset");
    } else {
        refuse(&st, ix, "float-while-set");
    }
    if op == 55 {
        // r28 L2: the Float slot (always passed) must be the Float.
        let mut wf = wix.clone();
        let fi = if ix.accounts.len() == 7 { 6 } else { 7 };
        wf.accounts[fi] = AccountMeta::new(other, false);
        let rr = m.process_instruction(&wf, &so);
        assert_eq!(format!("{:?}", rr.raw_result), format!("Err(Custom({}))", 100 + G_BAD_FLOAT), "v7 fee shadow {label}: wrong float slot");
        fee_row("op55-wrong-float-slot");
    }
    // Nobody stuck (op 41; op 55 since r28 L2): a wallet that cannot take the fee now gets nothing; the fee goes to
    // the Float (counted), and everything else ends as in the legacy run, so an emptied rent wallet never blocks.
    let fallback = |s: Vec<(Pubkey, Account)>, x: Instruction, what: &str| {
        let rf = m.process_instruction(&x, &s);
        assert_eq!(format!("{:?}", rf.raw_result), "Ok(())", "v7 fee shadow {label}: {what}");
        for (k, a0) in before {
            let (a, b) = (r.get_account(k).unwrap_or(a0), rf.get_account(k).unwrap_or(a0));
            if *k == cfg { assert_eq!(a.lamports, b.lamports); } else { assert_eq!(a, b, "v7 fee shadow {label}: {what} end state of {k}"); }
        }
        let wl = s.iter().find(|(k, _)| *k == w).unwrap().1.lamports;
        assert_eq!(rf.get_account(&w).map(|a| a.lamports).unwrap_or(wl), wl, "v7 fee shadow {label}: {what} wallet paid");
        fee_row(what);
    };
    let rent_min = m.sysvars.rent.minimum_balance(0);
    if gain > 0 && gain < rent_min {
        let mut empty = st.clone();
        empty.iter_mut().find(|(k, _)| *k == w).unwrap().1.lamports = 0;
        let what = match (op, ix.accounts.len()) {
            (41, _) => "op41-fallback-under-rent",
            (_, 7) => "op55-empty-fee-wallet-appends-via-float-self-paid",
            _ => "op55-empty-fee-wallet-appends-via-float-relayed",
        };
        fallback(empty, wix.clone(), what);
    }
    // r29 L-3: a fee wallet that is no longer a plain System account (assigned or re-created as program-owned,
    // executable, or data-holding after op 66 checked it) never takes the fee: Float + contributions up, wallet unchanged.
    for (what, owner, data, exe) in [("program-owned-wallet", program(), vec![], false),
        ("executable-wallet", mollusk_svm::program::loader_keys::LOADER_V3, vec![], true),
        ("system-data-wallet", Pubkey::default(), vec![0u8; 8], false)] {
        let mut odd = st.clone();
        odd.iter_mut().find(|(k, _)| *k == w).unwrap().1 = Account { lamports: w0, data, owner, executable: exe, rent_epoch: 0 };
        fallback(odd, wix.clone(), &format!("op{op}-{what}"));
    }
    // r29 L-3 alias rows: the fee wallet is the payer/relayer, the recipient or depositor (and, on a direct exit, the
    // payer and recipient at once). Against the legacy run on the same state, that account gains exactly the fee, the
    // Float loses it (and its counter does not move), and every other account ends the same.
    let mut roles: Vec<(&str, usize)> = vec![];
    if op == 41 { roles.push(("payer", 1)); roles.push(("recipient", 9)); } else { roles.push(("depositor", 3)); if ix.accounts.len() == 9 { roles.push(("relayer", 4)); } }
    for (role, i) in roles {
        let x = ix.accounts[i].pubkey;
        let Some((_, xa)) = before.iter().find(|(k, _)| *k == x) else { continue };
        if xa.owner != Pubkey::default() || !xa.data.is_empty() || xa.executable { continue; }
        let mut base = before.to_vec();
        { let e = &mut base.iter_mut().find(|(k, _)| *k == x).unwrap().1; e.lamports = e.lamports.max(1_000_000_000); }
        let rl = m.process_instruction(ix, &base);
        assert_eq!(format!("{:?}", rl.raw_result), "Ok(())", "v7 fee alias {label} {role}: legacy");
        let fb = &base.iter().find(|(k, _)| *k == float).unwrap().1;
        let g = rl.get_account(&float).unwrap_or(fb).lamports - fb.lamports;
        assert_eq!(g, gain, "v7 fee alias {label} {role}: same fee");
        let ra = m.process_instruction(&fee_ix(ix, x, true), &with_fee_dest(&base, &x));
        assert_eq!(format!("{:?}", ra.raw_result), "Ok(())", "v7 fee alias {label} {role}: wallet route");
        for (k, a0) in &base {
            let (p, q) = (rl.get_account(k).unwrap_or(a0), ra.get_account(k).unwrap_or(a0));
            if *k == float {
                assert_eq!(q.lamports, p.lamports - gain, "v7 fee alias {label} {role}: float lamports");
                assert_eq!(rd_u64(&q.data, FLOAT_CONTRIB), rd_u64(&fb.data, FLOAT_CONTRIB), "v7 fee alias {label} {role}: float counter");
            } else if *k == x {
                assert_eq!((q.lamports, &q.data, q.owner), (p.lamports + gain, &p.data, p.owner), "v7 fee alias {label} {role}: aliased account");
            } else if *k == cfg {
                assert_eq!(q.lamports, p.lamports, "v7 fee alias {label} {role}: config lamports");
            } else {
                assert_eq!(p, q, "v7 fee alias {label} {role}: end state of {k}");
            }
        }
        let both = op == 41 && ix.accounts[1].pubkey == ix.accounts[9].pubkey;
        fee_row(&format!("op{op}-alias-{}", if both { "payer-recipient" } else { role }));
    }
}
/// An address on the ed25519 curve (a possible key-backed wallet), derived from `tag`.
fn on_curve_key(tag: &[u8]) -> Pubkey {
    (0u32..).map(|i| { let mut t = tag.to_vec(); t.extend(i.to_le_bytes()); Pubkey::new_from_array(solana_sha256(&t)) }).find(|k| k.is_on_curve()).unwrap()
}
pub fn fee_shadow_summary() -> String {
    format!("V7 FEE SHADOW: rows {:?}; wallet-route CU minus legacy CU by op (min,max): {:?}", FEE_ROWS.lock().unwrap(), FEE_CU.lock().unwrap())
}

/// V7 B2 T2.5: run a pause op that must land, then check it moved no lamports anywhere, changed no account but
/// Config, and no Config byte but the paused byte.
fn v7_step(m: &Mollusk, s: &mut Vec<(Pubkey, Account)>, ix: &Instruction, label: &str) {
    let before = s.clone();
    let mut sub = subset(s, ix);
    invoke(m, &mut sub, ix, label);
    merge(s, sub);
    let cfg = config_pda();
    for (k, a) in s.iter() {
        let b = &before.iter().find(|(x, _)| x == k).unwrap().1;
        assert_eq!(a.lamports, b.lamports, "v7 t2.5 {label}: lamports of {k}");
        if *k != cfg { assert_eq!(a, b, "v7 t2.5 {label}: account {k} changed"); }
    }
    let (c0, c1) = (&before.iter().find(|(x, _)| *x == cfg).unwrap().1, &s.iter().find(|(x, _)| *x == cfg).unwrap().1);
    assert_eq!((c0.owner, c0.data.len()), (c1.owner, c1.data.len()), "v7 t2.5 {label}: config owner/size");
    for i in 0..c0.data.len() {
        if i != PAUSED_OFF { assert_eq!(c0.data[i], c1.data[i], "v7 t2.5 {label}: config byte {i} changed"); }
    }
}
fn v7_cfg_tail_zero(s: &[(Pubkey, Account)]) -> bool { s.iter().find(|(k, _)| *k == config_pda()).unwrap().1.data[180..256].iter().all(|&b| b == 0) }
fn v7_byte(s: &[(Pubkey, Account)]) -> u8 { s.iter().find(|(k, _)| *k == config_pda()).unwrap().1.data[PAUSED_OFF] }
fn v7_ix(op: u8, signer: Pubkey, signs: bool) -> Instruction {
    Instruction::new_with_bytes(program(), &[op], vec![AccountMeta::new(config_pda(), false), AccountMeta::new_readonly(signer, signs)])
}

fn unchanged(m: &Mollusk, accounts: &[(Pubkey, Account)], ix: &Instruction, label: &str) {
    let ix = prepared(ix);
    let r = m.process_instruction(&ix, accounts);
    assert!(r.raw_result.is_ok(), "{label} resend failed: {:?}", r.raw_result);
    for (k, acc) in accounts {
        let got = r.get_account(k).unwrap_or_else(|| panic!("{label} resend dropped {k}"));
        if acc.data.len() == SESSION_BYTES && got.data.len() == SESSION_BYTES {
            let old = u16::from_le_bytes(acc.data[TX_COUNT_OFF..TX_COUNT_OFF + 2].try_into().unwrap());
            let new = u16::from_le_bytes(got.data[TX_COUNT_OFF..TX_COUNT_OFF + 2].try_into().unwrap());
            // An identical upload does not count. Every other counted resend does.
            // Close sweeps the session, so it never reaches this branch.
            let bumped = ix.data.first().copied() != Some(46);
            let expect = if bumped { old.saturating_add(1) } else { old };
            assert_eq!(new, expect, "{label} tx count {old} -> {new}");
            let mut patched = got.data.clone();
            patched[TX_COUNT_OFF..TX_COUNT_OFF + 2].copy_from_slice(&old.to_le_bytes());
            assert_eq!(patched, acc.data, "{label} resend changed state");
            assert_eq!(got.lamports, acc.lamports, "{label} resend changed lamports");
            assert_eq!(got.owner, acc.owner, "{label} resend changed owner");
        } else {
            assert_eq!(Some(got), Some(acc), "{label} resend changed state");
        }
    }
}

fn rebind(accounts: &mut Vec<(Pubkey, Account)>, ix: &mut Instruction) {
    let digest = hash(&accounts[2].1.data);
    ix.data[1..33].copy_from_slice(&digest);
    let roles: [&[u8]; 6] = [b"input", b"progress", b"output", b"session", b"cache", b"query"];
    for (i, role) in roles.iter().enumerate() {
        let key = Pubkey::find_program_address(&[b"r4", accounts[1].0.as_ref(), &digest, role], &program()).0;
        accounts[i + 2].0 = key;
        ix.accounts[i + 2].pubkey = key;
    }
    let mut p: pool_stmt::setup::Progress = pool_stmt::binwire::decode_progress(
        pool_stmt::wire::decode(&accounts[3].1.data, 16384).unwrap(),
    )
    .unwrap();
    p.digest = digest;
    accounts[3].1.data =
        pool_stmt::wire::encode(&pool_stmt::binwire::encode_progress(&p), 16384).unwrap();
}

fn subset(accounts: &[(Pubkey, Account)], ix: &Instruction) -> Vec<(Pubkey, Account)> {
    let skip = crate::ix_sysvar();
    let mut v: Vec<(Pubkey, Account)> = vec![];
    for m in &ix.accounts {
        if m.pubkey == skip { continue; }
        if m.pubkey == program() && !v.iter().any(|(k, _)| *k == m.pubkey) {
            // The PG-1 relay names the program itself (P4).
            v.push((program(), mollusk_svm::program::create_program_account_loader_v3(&program())));
            continue;
        }
        if !v.iter().any(|(k, _)| *k == m.pubkey) {
            v.push(
                accounts
                    .iter()
                    .find(|(k, _)| *k == m.pubkey)
                    .cloned()
                    .unwrap_or((m.pubkey, Account::default())),
            );
        }
    }
    v
}

fn merge(accounts: &mut [(Pubkey, Account)], sub: Vec<(Pubkey, Account)>) {
    for (k, a) in sub {
        if let Some(slot) = accounts.iter_mut().find(|(x, _)| *x == k) {
            slot.1 = a;
        }
    }
}

fn arithmetic(m: &Mollusk, accounts: &[(Pubkey, Account)], ix: &Instruction, name: &str, error: &str) {
    assert_eq!(
        format!("{:?}", exec(m, ix, accounts).raw_result),
        error,
        "lifecycle {name} guard missing"
    );
}

fn stranger_at(ix: &Instruction) -> Instruction {
    let mut s = ix.clone();
    s.accounts[1].is_signer = false;
    s
}

fn control(m: &Mollusk, accounts: &[(Pubkey, Account)], ix: &Instruction, id: u32) {
    let r = exec(m, ix, accounts);
    assert_eq!(
        format!("{:?}", r.raw_result),
        format!("Err(Custom({}))", 100 + id),
        "lifecycle guard {id} missing"
    );
}

struct ParsedBundle {
    input: Vec<u8>,
    digest: [u8; 32],
    root: [u8; 36],
    nfhash: [u8; 32],
    recipient: Pubkey,
    c_out: [u8; 36],
    pub_amount: u64,
    pub_sign: u8,
}

fn parse_bundle(cached_dir: &str) -> ParsedBundle {
    let input = fs::read(format!("{cached_dir}/setup-input.bin")).unwrap();
    let digest = hash(&input);
    let statement: pool_stmt::setup::Input = pool_stmt::binwire::decode_input(&input).unwrap();
    let public: Vec<u32> = statement.public.iter().map(|v| v.as_canonical_u32()).collect();
    let mut root = [0u8; 36];
    let mut n = [0u8; 36];
    let mut c_out = [0u8; 36];
    for i in 0..9 {
        root[4 * i..4 * i + 4].copy_from_slice(&public[i].to_le_bytes());
        n[4 * i..4 * i + 4].copy_from_slice(&public[9 + i].to_le_bytes());
        c_out[4 * i..4 * i + 4].copy_from_slice(&public[35 + i].to_le_bytes());
    }
    let nfhash = hash(&n);
    let rec_bytes: Vec<u8> = public[18..34].iter().flat_map(|&v| (v as u16).to_le_bytes()).collect();
    let recipient = Pubkey::new_from_array(rec_bytes.try_into().unwrap());
    let pub_amount = (public[44] as u64)
        | ((public[45] as u64) << 16)
        | ((public[46] as u64) << 32)
        | ((public[47] as u64) << 48);
    let pub_sign = public[48] as u8;
    ParsedBundle { input, digest, root, nfhash, recipient, c_out, pub_amount, pub_sign }
}

/// Run a full live spend (exit, top-up, or private transfer) against the current on-chain
/// `(Pool, NoteTree, Config, Float)` accounts in `store`. Returns `(payout_cu, max_query_cu)`.
#[allow(clippy::too_many_arguments)]
fn run_live_spend(
    m: &Mollusk,
    store: &mut Vec<(Pubkey, Account)>,
    pool: Pubkey,
    notetree_key: Pubkey,
    config_key: Pubkey,
    float_key: Pubkey,
    system: Pubkey,
    payer: Pubkey,
    cached_dir: &str,
    packed_dir: &str,
    num_queries: u8,
    label: &str,
    test_topup_cap_guard: bool,
    // P3a: called with (op, store, ix) before ops 39/40/41 and with (100 + op, ...) right after each lands.
    hook: &mut dyn FnMut(u8, &[(Pubkey, Account)], &Instruction),
) -> (u64, u64, ParsedBundle) {
    let b = parse_bundle(cached_dir);
    let roles: [&[u8]; 6] = [b"input", b"progress", b"output", b"session", b"cache", b"query"];
    let pdas: Vec<(Pubkey, u8)> = roles
        .iter()
        .map(|r| Pubkey::find_program_address(&[b"r4", payer.as_ref(), &b.digest, r], &program()))
        .collect();
    let keys: Vec<Pubkey> = pdas.iter().map(|&(k, _)| k).collect();
    let bumps: Vec<u8> = pdas.iter().map(|&(_, bp)| bp).collect();
    let nf = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &b.nfhash], &program()).0;
    // P1a: no-cache suites, so role 4 (cache) is never created.
    let sizes = [b.input.len(), 16384, SETUP_FRAME_BYTES, SESSION_BYTES, 0, STAKE_BYTES];

    for k in &keys {
        if !store.iter().any(|(x, _)| x == k) {
            store.push((*k, Account::default()));
        }
    }
    if !store.iter().any(|(x, _)| *x == nf) {
        store.push((nf, Account::default()));
    }
    if !store.iter().any(|(x, _)| *x == b.recipient) {
        store.push((b.recipient, acct(vec![], Pubkey::default())));
    }
    if !store.iter().any(|(x, _)| *x == payer) {
        store.push((payer, acct(vec![], Pubkey::default())));
    }

    let pre = |role: usize| match role { 5 | 3 => 5, _ => 3 };
    let create_ix = |role: usize| -> Instruction {
        let mut d = vec![43];
        d.extend(b.digest);
        d.push(role as u8);
        d.extend((if role == 0 { b.input.len() as u16 } else { 0 }).to_le_bytes());
        let mut ix = Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(float_key, false),
                AccountMeta::new(payer, true),
                AccountMeta::new(keys[role], false),
                AccountMeta::new_readonly(system, false),
                if matches!(role, 0 | 1 | 2 | 4) {
                    AccountMeta::new(keys[pre(role)], false)
                } else {
                    AccountMeta::new_readonly(keys[pre(role)], false)
                },
                AccountMeta::new_readonly(config_key, false),
            ],
        );
        declare_session(ix, role as u8, &b.root, b.pub_sign, &b.recipient, b.pub_amount, pool, notetree_key, &b.nfhash)
    };

    for r in [5, 3, 0, 1, 2] {
        let ix = create_ix(r);
        // P4 PG-1 (birth_tx_count): a session born inside a CPI records 0 signatures; at top level it records 2.
        if r == 3 {
            let top = after(m, store, &ix, "p4 pg1-birth control");
            assert_eq!(session_txc(&top, &keys[3]), 2, "lifecycle p4 pg1-birth control");
            let cpi = after(m, store, &relay_ix(&[ix.clone()]), "p4 pg1-birth relay");
            assert_eq!(session_txc(&cpi, &keys[3]), 0, "lifecycle p4 pg1-birth");
        }
        for step in 0..sizes[r].div_ceil(10240) {
            let mut sub = subset(store, &ix);
            invoke(m, &mut sub, &ix, &format!("{label}-create-{r}-{step}"));
            merge(store, sub);
        }
    }
    let up = |i: usize, chunk: &[u8]| {
        let mut d = vec![46];
        d.extend(b.digest);
        d.push(0);
        d.extend(((i * 3600) as u32).to_le_bytes());
        d.extend(chunk);
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(keys[0], false),
                AccountMeta::new_readonly(keys[1], false),
                AccountMeta::new(keys[3], false),
            ],
        )
    };
    // P4 PG-1 (note_tx): two uploads relayed by CPI in one instruction add no signature. The same two
    // at top level in one transaction add the payer once.
    {
        let (u0, u1) = (up(0, &b.input[..3600]), up(1, &b.input[3600..7200]));
        let before = session_txc(store, &keys[3]);
        let cpi = after(m, store, &relay_ix(&[u0.clone(), u1.clone()]), "p4 pg1-note-tx relay");
        assert_eq!(session_txc(&cpi, &keys[3]), before, "lifecycle p4 pg1-note-tx");
        let sub = subset(store, &u0);
        let t = exec_tx(m, &[u0, u1], &sub);
        assert!(t.raw_result.is_ok(), "lifecycle p4 pg1-note-tx control: {:?}", t.raw_result);
        assert_eq!(session_txc(&t.resulting_accounts, &keys[3]), before + 1, "lifecycle p4 pg1-note-tx control");
    }
    for (i, chunk) in b.input.chunks(3600).enumerate() {
        let ix = up(i, chunk);
        let mut sub = subset(store, &ix);
        invoke(m, &mut sub, &ix, &format!("{label}-upload-in-{i}"));
        merge(store, sub);
    }
    for stage in 0..8u8 {
        let mut d = vec![30 + stage];
        d.extend(b.digest);
        let ix = Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new_readonly(keys[0], false),
                AccountMeta::new(keys[1], false),
                AccountMeta::new(keys[2], false),
                AccountMeta::new_readonly(payer, true),
                AccountMeta::new(keys[3], false),
            ],
        );
        let mut sub = subset(store, &ix);
        invoke(m, &mut sub, &ix, &format!("{label}-setup-{stage}"));
        merge(store, sub);
    }

    let mut lc_metas = vec![AccountMeta::new(pool, false), AccountMeta::new(payer, true)];
    for k in &keys {
        lc_metas.push(AccountMeta::new(*k, false));
    }
    lc_metas.push(AccountMeta::new(nf, false));
    lc_metas.push(AccountMeta::new(b.recipient, false));
    lc_metas.push(AccountMeta::new_readonly(system, false));
    lc_metas.push(AccountMeta::new(float_key, false));
    // P4: the NoteTree is read-only for ops 39, 40 and 42; op 41 (payout) alone writes it.
    lc_metas.push(AccountMeta::new_readonly(notetree_key, false));
    lc_metas.push(AccountMeta::new_readonly(config_key, false));
    let mut lc_data = vec![39];
    lc_data.extend(b.digest);
    lc_data.extend(b.nfhash);
    let mut lc = Instruction::new_with_bytes(program(), &lc_data, lc_metas);
    hook(39, store, &lc);
    {
        let mut sub = subset(store, &lc);
        invoke(m, &mut sub, &lc, &format!("{label}-attach"));
        merge(store, sub);
    }
    hook(139, store, &lc);
    let mut max_q = 0u64;
    // P1b: a relayed session is born capped. Seal the five trees, then one capped query per index.
    let capped = session_mode(store, &keys[3]) == 2;
    if capped {
        let base = bundle_base(packed_dir);
        for t in 0..5u8 {
            let w = fs::read(format!("{base}/cap/tree-{t}.bin")).unwrap();
            let ix = cap_ix(25, t, &b.digest, &keys, &bumps, payer, true, &w);
            let mut sub = subset(store, &ix);
            invoke(m, &mut sub, &ix, &format!("{label}-seal-{t}"));
            merge(store, sub);
        }
        for q in 0..num_queries {
            let bytes = fs::read(format!("{base}/capped/query-{q:02}.bin")).unwrap();
            let ix = cap_ix(24, q, &b.digest, &keys, &bumps, payer, true, &bytes);
            let mut sub = subset(store, &ix);
            let used = invoke(m, &mut sub, &ix, &format!("{label}-capped-query-{q}"));
            merge(store, sub);
            max_q = max_q.max(used);
        }
    }
    for q in (0..num_queries).filter(|_| !capped) {
        let payload = fs::read(format!("{packed_dir}/query-{q:02}.bin")).unwrap();
        let frame = pool_stmt::wire::encode(&payload, 4804).unwrap();
        for (i, chunk) in frame.chunks(3600).enumerate() {
            let mut d = vec![46];
            d.extend(b.digest);
            d.push(5);
            d.extend(((i * 3600) as u32).to_le_bytes());
            d.extend(chunk);
            let ix = Instruction::new_with_bytes(
                program(),
                &d,
                vec![
                    AccountMeta::new(payer, true),
                    AccountMeta::new(keys[5], false),
                    AccountMeta::new_readonly(keys[1], false),
                    AccountMeta::new(keys[3], false),
                ],
            );
            let mut sub = subset(store, &ix);
            invoke(m, &mut sub, &ix, &format!("{label}-upload-q-{q}-{i}"));
            merge(store, sub);
        }
        let ix = full_query_ix(q, &b.digest, &keys, &bumps, payer, true, &[]);
        let mut sub = subset(store, &ix);
        let used = invoke(m, &mut sub, &ix, &format!("{label}-query-{q}"));
        merge(store, sub);
        max_q = max_q.max(used);
    }

    lc.data[0] = 40;
    if b.pub_sign == 1 {
        let mut bad_ix = lc.clone();
        let wrong = Pubkey::new_unique();
        bad_ix.accounts[9].pubkey = wrong;
        let mut sub = subset(store, &bad_ix);
        sub.push((wrong, acct(vec![], Pubkey::default())));
        control(m, &sub, &bad_ix, 59);
    }
    hook(40, store, &lc);
    {
        let mut sub = subset(store, &lc);
        invoke(m, &mut sub, &lc, &format!("{label}-finalize"));
        merge(store, sub);
    }
    hook(140, store, &lc);

    lc.data[0] = 41;
    assert_eq!(lc.accounts[12].pubkey, notetree_key);
    // P4: op 41 with a read-only NoteTree is refused; the writable meta is what lands.
    control(m, &subset(store, &lc), &lc, 61);
    lc.accounts[12].is_writable = true;
    if test_topup_cap_guard && b.pub_sign == 1 && b.pub_amount > 0 {
        let mut cap_bad = store.clone();
        let cap = rd_u64(&cap_bad.iter().find(|(k, _)| *k == config_key).unwrap().1.data, 48);
        let pool_acc = cap_bad.iter_mut().find(|(k, _)| *k == pool).unwrap();
        wr_u64(&mut pool_acc.1.data, 92, cap - b.pub_amount + 1);
        control(m, &subset(&cap_bad, &lc), &lc, 62);
    }
    hook(41, store, &lc);
    let payout_cu = {
        let mut sub = subset(store, &lc);
        let used = invoke(m, &mut sub, &lc, &format!("{label}-payout"));
        merge(store, sub);
        used
    };
    hook(141, store, &lc);

    lc.data[0] = 42;
    lc.accounts[12].is_writable = false;
    {
        let mut sub = subset(store, &lc);
        invoke(m, &mut sub, &lc, &format!("{label}-close"));
        merge(store, sub);
    }
    (payout_cu, max_q, b)
}

pub fn run(so: &str, dir: &str, packed: &str) {
    let mut m = mollusk(
        &fs::read(so).unwrap(),
        262144,
        std::env::var("QUERY_CU").map(|v| v.parse().unwrap()).unwrap_or(1_400_000),
    );
    // r16: rent schedule from POOL_RENT (default 6,960 x 1.0); see main.rs rent_schedule.
    crate::set_rent(&mut m);
    m.sysvars.clock.slot = 100;
    m.sysvars.clock.unix_timestamp = 1_700_000_000;

    let b0 = parse_bundle(dir);
    let input = b0.input.clone();
    let digest = b0.digest;
    let root = b0.root;
    let nfhash = b0.nfhash;
    let recipient_key = b0.recipient;
    let c_out = b0.c_out;
    let pub_amount = b0.pub_amount;
    let pub_sign = b0.pub_sign;
    assert_eq!(pub_sign, 0, "primary lifecycle fixture must be exit (sign=0)");
    assert_eq!(pub_amount, 500_000_000, "primary lifecycle fixture pub_amount=0.5 SOL");

    // Load real deposit commitments to feed through on-chain op 53 (NO note-set fixtures!).
    let parent_dir = Path::new(dir).parent().unwrap();
    let (deposit_leaves, deposit_amounts): (Vec<[u8; 36]>, Vec<u64>) =
        if let Ok(raw) = fs::read(parent_dir.join("leaves.bin")) {
            let ls: Vec<[u8; 36]> = raw.chunks_exact(36).map(|c| c.try_into().unwrap()).collect();
            let amts = vec![1_000_000_000u64, 500_000_000u64][..ls.len()].to_vec();
            (ls, amts)
        } else if let Ok(raw) = fs::read(parent_dir.parent().unwrap().join("deposits-ab.bin")) {
            let ls: Vec<[u8; 36]> = raw.chunks_exact(36).map(|c| c.try_into().unwrap()).collect();
            (ls, vec![1_000_000_000u64, 800_000_000u64])
        } else {
            panic!("Missing real deposit commitments (leaves.bin or deposits-ab.bin) for {dir}");
        };

    let payer = Pubkey::new_from_array([0x61; 32]);
    let payer_b = Pubkey::new_from_array([0x62; 32]);
    let stranger = Pubkey::new_from_array([0x63; 32]);
    let gov_vault = Pubkey::new_from_array([0x77; 32]);
    let pool = Pubkey::find_program_address(&[b"pool-r4"], &program()).0;
    let notetree_key = Pubkey::find_program_address(&[b"notetree-r4"], &program()).0;
    let float_key = Pubkey::find_program_address(&[b"float-r4"], &program()).0;
    let config_key = Pubkey::find_program_address(&[b"config-r4"], &program()).0;
    let nf = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &nfhash], &program()).0;
    let roles: [&[u8]; 6] = [b"input", b"progress", b"output", b"session", b"cache", b"query"];
    let pdas: Vec<(Pubkey, u8)> = roles
        .iter()
        .map(|r| Pubkey::find_program_address(&[b"r4", payer.as_ref(), &digest, r], &program()))
        .collect();
    let keys: Vec<Pubkey> = pdas.iter().map(|&(k, _)| k).collect();
    let bumps: Vec<u8> = pdas.iter().map(|&(_, b)| b).collect();
    let keys_b: Vec<Pubkey> = roles
        .iter()
        .map(|r| Pubkey::find_program_address(&[b"r4", payer_b.as_ref(), &digest, r], &program()).0)
        .collect();

    let system_acc = mollusk_svm::program::keyed_account_for_system_program();
    let system = system_acc.0;

    // ---- 1. Owner float & config initialization (op 47, Rule A pre-funding) ----
    let init_ix = |gov: Pubkey, ft: u64, vc: u64| -> Instruction {
        let mut d = vec![47];
        d.extend(gov.as_ref());
        d.extend(ft.to_le_bytes());
        d.extend(vc.to_le_bytes());
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(config_key, false),
                AccountMeta::new(float_key, false),
                AccountMeta::new_readonly(system, false),
                AccountMeta::new_readonly(program_data_pda(), false),
            ],
        )
    };
    let mut init_accs = vec![
        (payer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
        (config_key, Account { lamports: 1, ..Account::default() }),
        (float_key, Account { lamports: 1, ..Account::default() }),
        system_acc.clone(),
        (program_data_pda(), program_data_account(&payer)),
    ];
    let float_seed = 900_000_000u64;
    let value_cap = 2_000_000_000u64; // 2.0 SOL cap
    {
        let mut ix = init_ix(gov_vault, float_seed, value_cap);
        ix.data.pop();
        control(&m, &init_accs, &ix, 49);
    }
    control(&m, &init_accs, &init_ix(Pubkey::default(), float_seed, value_cap), 49);
    control(&m, &init_accs, &init_ix(gov_vault, float_seed, 0), 49);
    {
        let who = Pubkey::new_from_array([0x9a; 32]);
        let mut bad = init_accs.clone();
        bad[0] = (who, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) });
        let mut ix = init_ix(gov_vault, float_seed, value_cap);
        ix.accounts[0] = AccountMeta::new(who, true);
        control(&m, &bad, &ix, 70);
    }
    {
        let mut bad = init_accs.clone();
        bad[4].1.data[12] = 0;
        control(&m, &bad, &init_ix(gov_vault, float_seed, value_cap), 70);
    }
    let mut cu = vec![];
    cu.push(invoke(&m, &mut init_accs, &init_ix(gov_vault, float_seed, value_cap), "init-config-float"));
    control(&m, &init_accs, &init_ix(gov_vault, float_seed, value_cap), 49);
    let config_acc = init_accs[1].1.clone();
    let mut float_acc = init_accs[2].1.clone();
    assert_eq!(config_acc.data.len(), CONFIG_BYTES);
    assert_eq!(config_acc.data[0], CONFIG_VERSION, "lifecycle p2 config-version");
    assert_eq!(&config_acc.data[8..40], gov_vault.as_ref());
    assert_eq!(rd_u64(&config_acc.data, 40), float_seed);
    assert_eq!(rd_u64(&config_acc.data, 48), value_cap);
    assert_eq!(config_acc.data[72], 4, "lifecycle p1a launch suite");
    assert_eq!(config_acc.data[73], 42, "lifecycle p1a launch suite");
    assert_eq!(rd_u16(&config_acc.data, 74), 0, "lifecycle p1a launch suite");
    assert!(config_acc.data[76..104].iter().all(|&b| b == 0));
    assert_eq!(rd_u64(&config_acc.data, 104), 100_000, "lifecycle contrib default missing");
    assert!(config_acc.data[112..168].iter().all(|&b| b == 0));
    assert_eq!(rd_u16(&config_acc.data, 168), 9_000, "lifecycle p2 deadline default");
    assert!(config_acc.data[170..256].iter().all(|&b| b == 0));
    assert_eq!(float_acc.data.len(), FLOAT_BYTES);
    assert_eq!(float_acc.data[0], ACCOUNT_VERSION);

    // ---- 2. Pool & NoteTree initialization (op 54, Rule A, EMPTY tree) ----
    let init_pool_ix = |max_pub: u64| -> Instruction {
        let mut d = vec![54];
        d.extend(max_pub.to_le_bytes());
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(payer, true),
                AccountMeta::new(pool, false),
                AccountMeta::new(notetree_key, false),
                AccountMeta::new_readonly(system, false),
                AccountMeta::new_readonly(program_data_pda(), false),
            ],
        )
    };
    let mut init_pool_accs = vec![
        (payer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
        (pool, Account { lamports: 1, ..Account::default() }),
        (notetree_key, Account { lamports: 1, ..Account::default() }),
        system_acc.clone(),
        (program_data_pda(), program_data_account(&payer)),
    ];
    {
        let who = Pubkey::new_from_array([0x9b; 32]);
        let mut bad = init_pool_accs.clone();
        bad[0] = (who, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) });
        let mut ix = init_pool_ix(500_000_000);
        ix.accounts[0] = AccountMeta::new(who, true);
        control(&m, &bad, &ix, 70);
    }
    control(&m, &init_pool_accs, &init_pool_ix(0), 49);
    cu.push(invoke(&m, &mut init_pool_accs, &init_pool_ix(500_000_000), "init-pool-notetree"));
    control(&m, &init_pool_accs, &init_pool_ix(500_000_000), 49); // re-init refused
    let mut pool_acc = init_pool_accs[1].1.clone();
    let mut notetree_acc = init_pool_accs[2].1.clone();
    let pool_min = m.sysvars.rent.minimum_balance(POOL_BYTES);
    let notetree_min = m.sysvars.rent.minimum_balance(NOTETREE_BYTES);
    assert_eq!(pool_acc.lamports, pool_min);
    assert_eq!(notetree_acc.lamports, notetree_min);
    assert_eq!(notetree_acc.data.len(), NOTETREE_BYTES);
    assert_eq!(notetree_acc.data[0], ACCOUNT_VERSION);
    assert_eq!(notetree_acc.data[1], 20);
    assert_eq!(rd_u16(&notetree_acc.data, 2), ROOT_RING_LEN as u16);
    assert_eq!(rd_u32(&notetree_acc.data, 4), 0); // next_index == 0
    assert_eq!(rd_u32(&notetree_acc.data, 12), 1); // root_count == 1 (EMPTY_ROOT)
    assert_bucket_counters_stay_zero(&notetree_acc.data);
    assert_eq!(&pool_acc.data[4..40], &pool_stmt::notetree::empty_root_bytes()[..]);
    assert_eq!(rd_u64(&pool_acc.data, 84), 0);

    // ---- 3. Real On-Chain Deposits (op 53): User A + User B, plus deposit/cap/tree guards ----
    let deposit_at = |who: Pubkey, amount: u64, pre: &[u8; 36], claimed: &[u8; 36], pda_leaf: &[u8; 36]| -> Instruction {
        let mut d = vec![53];
        d.extend(amount.to_le_bytes());
        d.extend_from_slice(pre);
        d.extend_from_slice(claimed);
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(who, true),
                AccountMeta::new(pool, false),
                AccountMeta::new(notetree_key, false),
                AccountMeta::new_readonly(config_key, false),
                AccountMeta::new_readonly(system, false),
                AccountMeta::new(crate::notes::pending_pda(pda_leaf), false),
                AccountMeta::new(crate::notes::seen_pda(pda_leaf), false),
            ],
        )
    };
    let deposit_ix = |who: Pubkey, amount: u64, pre: &[u8; 36], cm: &[u8; 36]| deposit_at(who, amount, pre, cm, cm);
    let refund_ix = |who: Pubkey, cm: &[u8; 36]| -> Instruction {
        Instruction::new_with_bytes(
            program(),
            &[56],
            vec![
                AccountMeta::new(crate::notes::pending_pda(cm), false),
                AccountMeta::new(pool, false),
                AccountMeta::new(notetree_key, false),
                AccountMeta::new(who, true),
            ],
        )
    };
    let append_ix = |who: Pubkey, cm: &[u8; 36]| -> Instruction {
        Instruction::new_with_bytes(
            program(),
            &[55],
            vec![
                AccountMeta::new(crate::notes::pending_pda(cm), false),
                AccountMeta::new(pool, false),
                AccountMeta::new(notetree_key, false),
                AccountMeta::new(who, false),
                // P3a: the self-paid append credits the escrowed fee to the float (V7 7.7: the fee sink, then Config;
                // r28 L2: then the Float, always).
                AccountMeta::new(float_key, false),
                AccountMeta::new_readonly(config_key, false),
                AccountMeta::new(float_key, false),
            ],
        )
    };
    // Real deposit notes. Leaves must match the proof fixtures bit for bit.
    let deposit_specs: &[(u8, u64)] = if parent_dir.ends_with("a-exit") {
        &[(0xA1, 1_000_000_000), (0xB1, 800_000_000)]
    } else if parent_dir.join("leaves.bin").exists() {
        // The prover bench's own notes (integrate/prover src/bin/native_bench.rs and scripts/run-wasm.mjs):
        // note A from seed [0x11; 32] (1 SOL, the spent note) and note B from seed [0x33; 32] (0.5 SOL).
        &[(0x11, 1_000_000_000), (0x33, 500_000_000)]
    } else {
        &[]
    };
    let mut deposit_bound: Vec<([u8; 36], [u8; 36], u64)> = Vec::new();
    if !deposit_specs.is_empty() {
        assert_eq!(deposit_specs.len(), deposit_leaves.len(), "fixture leaf count");
        for (i, &(seed, amt)) in deposit_specs.iter().enumerate() {
            let (pre, leaf) = pre_and_leaf(seed, amt);
            assert_eq!(leaf, deposit_leaves[i], "seed {seed:#x} does not open fixture leaf {i}");
            assert_eq!(amt, deposit_amounts[i]);
            deposit_bound.push((pre, leaf, amt));
        }
    } else {
        // Unknown fixture: still bind each file leaf to a fresh pre of the declared amount.
        // The root check below fails if these are not the notes the proof used.
        for (cm, amt) in deposit_leaves.iter().zip(deposit_amounts.iter()) {
            let (pre, leaf) = pre_and_leaf(0xA1, *amt);
            assert_eq!(&leaf, cm, "this fixture has no known pre-image for amount {amt}");
            deposit_bound.push((pre, leaf, *amt));
        }
    }
    let mut dep_accs = vec![
        (payer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
        (pool, pool_acc.clone()),
        (notetree_key, notetree_acc.clone()),
        (config_key, config_acc.clone()),
        system_acc.clone(),
        // P3a: a self-paid append credits the escrowed fee to the float.
        (float_key, float_acc.clone()),
    ];
    let (ok_pre, ok_cm) = pre_and_leaf(0xF1, 100);
    // The pending PDA is not in dep_accs. subset fills it as an empty system account.
    let dep_guard = |accs: &[(Pubkey, Account)], ix: &Instruction, id: u32| {
        control(&m, &subset(accs, ix), ix, id);
    };
    // Guard 60 (G_BAD_DEPOSIT): zero amount, non-signer, non-canonical pre (>= p), short data
    dep_guard(&dep_accs, &deposit_ix(payer, 0, &ok_pre, &ok_cm), 60);
    {
        let mut ix = deposit_ix(payer, 100, &ok_pre, &ok_cm);
        ix.accounts[0].is_signer = false;
        dep_guard(&dep_accs, &ix, 60);
    }
    {
        let mut bad_pre = ok_pre;
        bad_pre[0..4].copy_from_slice(&pool_stmt::notetree::KOALABEAR_PRIME.to_le_bytes());
        dep_guard(&dep_accs, &deposit_ix(payer, 100, &bad_pre, &ok_cm), 60);
    }
    {
        let mut ix = deposit_ix(payer, 100, &ok_pre, &ok_cm);
        ix.data.pop();
        dep_guard(&dep_accs, &ix, 60);
    }
    // F1: pay the minimum with the pre-image of a 0.5 SOL note, but claim the 0.5 SOL leaf.
    // The accounts are the PDAs of the leaf the program computes from the amount it would transfer.
    // Honest code rejects before the transfer. A mutant that stores the claimed leaf instead is caught
    // by the success branch, without reading the 165 code.
    {
        let amount = 10_000_000u64;
        let (pre_half, cm_half) = pre_and_leaf(0xA2, 500_000_000);
        let computed = pool_stmt::notetree::commit_note_bytes(&pre_half, amount).unwrap();
        assert_ne!(computed, cm_half, "0.5 SOL leaf must differ from the minimum-deposit leaf");
        let ix = deposit_at(payer, amount, &pre_half, &cm_half, &computed);
        let sub = subset(&dep_accs, &ix);
        let r = m.process_instruction(&ix, &sub);
        if r.raw_result.is_ok() {
            let stored = r.get_account(&crate::notes::pending_pda(&computed)).expect("pending").data.clone();
            assert_ne!(&stored[9..45], &cm_half[..], "lifecycle underpay leaf missing");
            panic!("lifecycle guard 65 missing");
        }
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(165))", "lifecycle guard 65 missing");
        let pool_after = r.get_account(&pool).expect("pool account");
        let nt_after = r.get_account(&notetree_key).expect("notetree account");
        assert_eq!(pool_after.lamports, dep_accs[1].1.lamports, "mismatched deposit must not transfer");
        assert_eq!(rd_u32(&nt_after.data, 4), rd_u32(&dep_accs[2].1.data, 4), "mismatched deposit must not append");
    }
    // 1 lamport with a matching leaf is rejected by the 0.01 SOL floor. The pool does not move.
    {
        let (pre_one, cm_one) = pre_and_leaf(0xF5, 1);
        let ix = deposit_ix(payer, 1, &pre_one, &cm_one);
        let sub = subset(&dep_accs, &ix);
        let r = m.process_instruction(&ix, &sub);
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(166))", "lifecycle guard 66 missing");
        assert_eq!(r.get_account(&pool).expect("pool").lamports, dep_accs[1].1.lamports, "1 lamport deposit must not transfer");
    }
    {
        let air = pool_stmt::t128s10::air();
        let mut pre_b = [0u8; 36];
        for i in 0..9 {
            pre_b[4 * i..4 * i + 4].copy_from_slice(&((i as u32 + 1) * 17).to_le_bytes());
        }
        let amount = u64::MAX;
        let got = pool_stmt::notetree::commit_note_bytes(&pre_b, amount).unwrap();
        let pre = pool_stmt::notetree::decode_digest(&pre_b).unwrap();
        let expect = pool_stmt::notetree::encode_digest(&air.commit_note(pre, amount));
        assert_eq!(got, expect, "lifecycle u64 max limbs");
    }
    // Guard 61 (G_BAD_NOTETREE): wrong version, wrong depth. Amount is bound so the bind check passes.
    {
        let mut bad = dep_accs.clone();
        bad[2].1.data[0] = 2;
        dep_guard(&bad, &deposit_ix(payer, 100, &ok_pre, &ok_cm), 61);
    }
    {
        let mut bad = dep_accs.clone();
        bad[2].1.data[1] = 19;
        dep_guard(&bad, &deposit_ix(payer, 100, &ok_pre, &ok_cm), 61);
    }
    // V7 rollover 7.3: op 53 takes no tree slot (the high-water refusal is gone). A full tree 0 still records the
    // pending; op 55 appends it into whatever tree is active.
    {
        let mut full = dep_accs.clone();
        let whole = pool_stmt::notetree::TREE_CAPACITY;
        wr_u32(&mut full[2].1.data, 4, whole);
        let (pre_f, cm_f) = pre_and_leaf(0xF0, 10_000_000);
        let ix = deposit_ix(payer, 10_000_000, &pre_f, &cm_f);
        let r = m.process_instruction(&ix, &subset(&full, &ix));
        assert!(r.raw_result.is_ok(), "v7 op 53 on a full tree 0: {:?}", r.raw_result);
        assert_eq!(rd_u32(&r.get_account(&notetree_key).unwrap().data, 16), 1, "v7 op 53 on a full tree 0 records the pending");
    }
    // Guard 66: matching leaf, one lamport under the 0.01 SOL minimum. Nothing moves.
    {
        let (pre_min, cm_min) = pre_and_leaf(0xF2, 9_999_999);
        let ix = deposit_ix(payer, 9_999_999, &pre_min, &cm_min);
        let sub = subset(&dep_accs, &ix);
        let r = m.process_instruction(&ix, &sub);
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(166))", "lifecycle guard 66 missing");
        let pool_after = r.get_account(&pool).expect("pool account");
        assert_eq!(pool_after.lamports, dep_accs[1].1.lamports, "under-minimum deposit must not transfer");
    }
    // V7 rollover 7.3: deposits no longer stop at half the tree. An already-recorded pending still appends there.
    {
        let high = pool_stmt::notetree::DEPOSIT_HIGH_WATER;
        let (pre_ok, cm_ok) = pre_and_leaf(0xF3, 10_000_000);
        let ix = deposit_ix(payer, 10_000_000, &pre_ok, &cm_ok);
        let mut sub = subset(&dep_accs, &ix);
        let r = m.process_instruction(&ix, &sub);
        assert!(r.raw_result.is_ok(), "minimum deposit on an empty tree: {:?}", r.raw_result);
        for (k, acc) in sub.iter_mut() {
            if let Some(updated) = r.get_account(k) {
                *acc = updated.clone();
            }
        }
        let mut blocked = sub.clone();
        wr_u32(&mut blocked.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, high);
        let (pre_b, cm_b) = pre_and_leaf(0xF4, 10_000_000);
        let bx = deposit_ix(payer, 10_000_000, &pre_b, &cm_b);
        let r = m.process_instruction(&bx, &subset(&blocked, &bx));
        assert!(r.raw_result.is_ok(), "v7 op 53 past the old high-water: {:?}", r.raw_result);
        wr_u32(&mut sub.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, high);
        let ax = append_ix(payer, &cm_ok);
        sub.push((float_key, float_acc.clone()));
        let asub = subset(&sub, &ax);
        let r = m.process_instruction(&ax, &asub);
        assert!(r.raw_result.is_ok(), "payout append blocked by deposit high-water: {:?}", r.raw_result);
        let nt_after = r.get_account(&notetree_key).expect("notetree");
        assert_eq!(rd_u32(&nt_after.data, 4), high + 1, "payout append blocked by deposit high-water");
    }
    // ---- V7 rollover, ops 53/55/56/65 (tree-rollover.md tests 2, 5, 7, 9, 12): two pendings reserved before tree 0
    // fills; the first seals tree 0, the second lands at leaf 0 of tree 1.
    {
        let cap = pool_stmt::notetree::TREE_CAPACITY;
        let (t1, _) = Pubkey::find_program_address(&[b"notetree-r4", &1u32.to_le_bytes()], &program());
        let (t2, _) = Pubkey::find_program_address(&[b"notetree-r4", &2u32.to_le_bytes()], &program());
        let open65 = |active: Pubkey, new: Pubkey| Instruction::new_with_bytes(program(), &[65], vec![
            AccountMeta::new(payer, true), AccountMeta::new_readonly(pool, false), AccountMeta::new(active, false),
            AccountMeta::new(new, false), AccountMeta::new_readonly(system, false)]);
        let with_tree = |ix: &Instruction, t: Pubkey, w: bool| { let mut x = ix.clone(); x.accounts.push(if w { AccountMeta::new(t, false) } else { AccountMeta::new_readonly(t, false) }); x };
        let nt = |s: &[(Pubkey, Account)], k: Pubkey| s.iter().find(|(x, _)| *x == k).unwrap().1.data.clone();
        let lam = |s: &[(Pubkey, Account)], k: Pubkey| s.iter().find(|(x, _)| *x == k).unwrap().1.lamports;
        let mut s = dep_accs.clone();
        s.push((t1, Account::default()));
        s.push((t2, Account::default()));
        let (pre_a, cm_a) = pre_and_leaf(0xE1, 10_000_000);
        let (pre_b, cm_b) = pre_and_leaf(0xE2, 10_000_000);
        for (pre, cm, l) in [(&pre_a, &cm_a, "v7-roll-bind-a"), (&pre_b, &cm_b, "v7-roll-bind-b")] {
            let ix = deposit_ix(payer, 10_000_000, pre, cm);
            s.push((crate::notes::pending_pda(cm), Account::default()));
            s.push((crate::notes::seen_pda(cm), Account::default()));
            let mut sub = subset(&s, &ix);
            invoke(&m, &mut sub, &ix, l);
            merge(&mut s, sub);
        }
        assert_eq!(rd_u32(&nt(&s, notetree_key), 16), 2);
        wr_u32(&mut s.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, cap - 1);
        // Test 2: the crank at the last slot without a standby fails and changes nothing; op 56 is open there.
        control(&m, &subset(&s, &append_ix(payer, &cm_a)), &append_ix(payer, &cm_a), 94);
        {
            let rx = refund_ix(payer, &cm_a);
            let r = exec(&m, &rx, &subset(&s, &rx));
            assert!(r.raw_result.is_ok(), "v7 op 56 open at the last slot without a standby: {:?}", r.raw_result);
            // A trailing tree while Pool.active is 0 reads as the relayed form; this pending is self-paid.
            let rx2 = with_tree(&rx, notetree_key, false);
            control(&m, &subset(&s, &rx2), &rx2, 60);
        }
        // Test 7, op 65 refusals on this state: wrong new address (active+2), payer not signing, wrong active tree.
        control(&m, &subset(&s, &open65(notetree_key, t2)), &open65(notetree_key, t2), 101);
        {
            let mut ns = open65(notetree_key, t1);
            ns.accounts[0].is_signer = false;
            control(&m, &subset(&s, &ns), &ns, 2);
            let mut ro = open65(notetree_key, t1);
            ro.accounts[3].is_writable = false;
            control(&m, &subset(&s, &ro), &ro, 101);
            let mut d2 = open65(notetree_key, t1);
            d2.data.push(0);
            control(&m, &subset(&s, &d2), &d2, 100);
        }
        let payer0 = lam(&s, payer);
        let ox = open65(notetree_key, t1);
        let mut sub = subset(&s, &ox);
        let open_cu = invoke(&m, &mut sub, &ox, "v7-open-tree-1");
        merge(&mut s, sub);
        let rent_tree = m.sysvars.rent.minimum_balance(NOTETREE_BYTES);
        assert_eq!(lam(&s, payer), payer0 - rent_tree, "v7 op 65 payer pays the rent");
        assert_eq!(nt(&s, notetree_key)[27], 1, "v7 op 65 sets standby_ready");
        control(&m, &subset(&s, &ox), &ox, 100);
        // Test 9: a standby closes op 56.
        control(&m, &subset(&s, &refund_ix(payer, &cm_a)), &refund_ix(payer, &cm_a), 76);
        // Test 1 (crank): A fills the last slot, seals tree 0, makes tree 1 active.
        let pool0 = s.iter().find(|(k, _)| *k == pool).unwrap().1.data.clone();
        let ax = append_ix(payer, &cm_a);
        let mut sub = subset(&s, &ax);
        let seal_cu = invoke(&m, &mut sub, &ax, "v7-seal-crank");
        merge(&mut s, sub);
        let t0 = nt(&s, notetree_key);
        let pd = s.iter().find(|(k, _)| *k == pool).unwrap().1.data.clone();
        assert_eq!((rd_u32(&t0, 4), t0[25], rd_u64(&t0, 28), rd_u32(&pd, 100)), (cap, 1, m.sysvars.clock.slot, 1), "v7 seal");
        assert_eq!(rd_u64(&pd, 84), rd_u64(&pool0, 84) + 1, "v7 note_count +1");
        assert_eq!(rd_u32(&t0, 16), 1, "v7 pending counter");
        // Test 5: B, reserved before the seal, now needs the active tree trailing. Without it, or with tree 0, refused.
        control(&m, &subset(&s, &append_ix(payer, &cm_b)), &append_ix(payer, &cm_b), 99);
        let bt0 = with_tree(&append_ix(payer, &cm_b), notetree_key, true);
        control(&m, &subset(&s, &bt0), &bt0, 99);
        // Test 9, active > 0: op 56 reads the active tree. Without it: malformed. Not at the last slot: closed.
        let r56 = with_tree(&refund_ix(payer, &cm_b), t1, false);
        control(&m, &subset(&s, &refund_ix(payer, &cm_b)), &refund_ix(payer, &cm_b), 60);
        control(&m, &subset(&s, &r56), &r56, 76);
        {
            let mut last1 = s.clone();
            wr_u32(&mut last1.iter_mut().find(|(k, _)| *k == t1).unwrap().1.data, 4, cap - 1);
            // V7 r3 reviewer A-2 (S6): through `invoke`, so the tree shadow reruns this refund with a look-alike tree k in
            // the trailing slot (op56-slot4-treek); before, op 56 only ever ran the shadow with tree 0 active.
            let mut sub = subset(&last1, &r56);
            invoke(&m, &mut sub, &r56, "v7-op56-refund-tree-1-last-slot");
            let r56t0 = with_tree(&refund_ix(payer, &cm_b), notetree_key, false);
            control(&m, &subset(&last1, &r56t0), &r56t0, 99);
        }
        // A valid, unsealed tree that is not the active one (the standby tree 2) is refused as the target.
        {
            let mut sb = s.clone();
            wr_u32(&mut sb.iter_mut().find(|(k, _)| *k == t1).unwrap().1.data, 4, 629_146);
            let ox2 = open65(t1, t2);
            let mut sub = subset(&sb, &ox2);
            invoke(&m, &mut sub, &ox2, "v7-open-tree-2-early");
            merge(&mut sb, sub);
            let b2 = with_tree(&append_ix(payer, &cm_b), t2, true);
            control(&m, &subset(&sb, &b2), &b2, 99);
            let r2 = with_tree(&refund_ix(payer, &cm_b), t2, false);
            control(&m, &subset(&sb, &r2), &r2, 99);
        }
        let bx = with_tree(&append_ix(payer, &cm_b), t1, true);
        let frozen = nt(&s, notetree_key);
        let mut sub = subset(&s, &bx);
        let k1_cu = invoke(&m, &mut sub, &bx, "v7-append-tree-1");
        merge(&mut s, sub);
        let t1d = nt(&s, t1);
        let pd = s.iter().find(|(k, _)| *k == pool).unwrap().1.data.clone();
        assert_eq!((rd_u32(&t1d, 4), rd_u32(&t1d, 8), rd_u32(&t1d, 12), rd_u32(&pd, 100)), (1, 1, 2, 1), "v7 leaf 0 of tree 1");
        assert_eq!(&pd[4..40], &t1d[RING_OFF + 36..RING_OFF + 72], "v7 pool root is tree 1's");
        assert_eq!(rd_u64(&pd, 84), rd_u64(&pool0, 84) + 2, "v7 note_count cumulative");
        let mut want = frozen.clone();
        wr_u32(&mut want, 16, 0);
        assert_eq!(nt(&s, notetree_key), want, "v7 sealed tree 0 frozen (only the pool-wide pending counter moves)");
        // Test 6: a sealed tree takes no append even when named active (a forged pool pointer).
        {
            let mut bad = s.clone();
            wr_u32(&mut bad.iter_mut().find(|(k, _)| *k == pool).unwrap().1.data, 100, 0);
            let (pre_c, cm_c) = pre_and_leaf(0xE3, 10_000_000);
            let ix = deposit_ix(payer, 10_000_000, &pre_c, &cm_c);
            bad.push((crate::notes::pending_pda(&cm_c), Account::default()));
            bad.push((crate::notes::seen_pda(&cm_c), Account::default()));
            let mut sub = subset(&bad, &ix);
            invoke(&m, &mut sub, &ix, "v7-roll-bind-c");
            merge(&mut bad, sub);
            control(&m, &subset(&bad, &append_ix(payer, &cm_c)), &append_ix(payer, &cm_c), 99);
        }
        // Test 7 on tree 1: below 60% refused at 5n = 3cap - 1 (integer form), allowed at 60%; opens PDA(2) by the
        // stored-bump address of tree 1; copies the capacity; tree 2 header.
        {
            let mut o = s.clone();
            let set_next = |o: &mut Vec<(Pubkey, Account)>, n: u32| wr_u32(&mut o.iter_mut().find(|(k, _)| *k == t1).unwrap().1.data, 4, n);
            set_next(&mut o, 629_145);
            let ox2 = open65(t1, t2);
            control(&m, &subset(&o, &ox2), &ox2, 100);
            // Capacity 16 (the rehearsal value) on tree 1: 9 of 16 refused, 10 of 16 allowed, copied to tree 2.
            wr_u32(&mut o.iter_mut().find(|(k, _)| *k == t1).unwrap().1.data, 36, 16);
            set_next(&mut o, 9);
            control(&m, &subset(&o, &ox2), &ox2, 100);
            set_next(&mut o, 10);
            // A pre-funded new tree: the payer pays only the shortfall.
            o.iter_mut().find(|(k, _)| *k == t2).unwrap().1.lamports = 1_000_000;
            let p0 = lam(&o, payer);
            let mut sub = subset(&o, &ox2);
            invoke(&m, &mut sub, &ox2, "v7-open-tree-2");
            merge(&mut o, sub);
            assert_eq!(lam(&o, payer), p0 - (rent_tree - 1_000_000), "v7 op 65 pays only the shortfall");
            assert_eq!(lam(&o, t2), rent_tree);
            let t2d = nt(&o, t2);
            let b2 = Pubkey::find_program_address(&[b"notetree-r4", &2u32.to_le_bytes()], &program()).1;
            assert_eq!((t2d[0], t2d[1], rd_u16(&t2d, 2), rd_u32(&t2d, 4), rd_u32(&t2d, 8), rd_u32(&t2d, 12), rd_u32(&t2d, 16)), (1, 20, ROOT_RING_LEN as u16, 0, 0, 1, 0), "v7 tree 2 header");
            assert_eq!((rd_u32(&t2d, 20), t2d[24], t2d[25], t2d[26], t2d[27], rd_u64(&t2d, 28), rd_u32(&t2d, 36)), (2, 0, 0, b2, 0, 0, 16), "v7 tree 2 rollover header");
            assert_eq!(&t2d[RING_OFF..RING_OFF + 36], &pool_stmt::notetree::empty_root_bytes()[..], "v7 tree 2 empty root");
            assert!(t2d[RING_OFF + 36..].iter().all(|&b| b == 0) && t2d[40..RING_OFF].iter().all(|&b| b == 0), "v7 tree 2 rest zero");
            assert_eq!(nt(&o, t1)[27], 1);
            assert_eq!(o.iter().find(|(k, _)| *k == t2).unwrap().1.owner, program());
            // A pre-funded account over the rent: the payer pays nothing.
            let mut rich = s.clone();
            set_next(&mut rich, 629_146);
            rich.iter_mut().find(|(k, _)| *k == t2).unwrap().1.lamports = rent_tree + 5;
            let p0 = lam(&rich, payer);
            let r = exec(&m, &ox2, &subset(&rich, &ox2));
            assert!(r.raw_result.is_ok(), "v7 op 65 at 60% of the real capacity: {:?}", r.raw_result);
            assert_eq!(r.get_account(&payer).unwrap().lamports, p0, "v7 op 65 pays nothing over the rent");
            // V7 7.6: the singleton PDAs are compiled for this cluster's program id; the same ELF at another id refuses
            // every lifecycle op before reading an account (G_WRONG_PROGRAM), here the op 65 that just passed.
            {
                let other = Pubkey::new_from_array([0xbb; 32]);
                let elf = fs::read(so).unwrap();
                let mut m2 = mollusk(&elf, 262144, 1_400_000);
                crate::set_rent(&mut m2);
                m2.add_program_with_loader_and_elf(&other, &LOADER_V3, &elf);
                let mut wx = ox2.clone();
                wx.program_id = other;
                let r = m2.process_instruction(&wx, &subset(&rich, &wx));
                assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(202))", "v7 7.6 wrong program id");
            }
            // The new account must be an empty System account.
            for (what, f) in [("owner", 0u8), ("data", 1u8)] {
                let mut x = rich.clone();
                let a = &mut x.iter_mut().find(|(k, _)| *k == t2).unwrap().1;
                if f == 0 { a.owner = program(); } else { a.data = vec![0]; }
                let r = exec(&m, &ox2, &subset(&x, &ox2));
                assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(201))", "v7 op 65 new tree {what}");
            }
            // A sealed active tree cannot open.
            let mut sealed = rich.clone();
            sealed.iter_mut().find(|(k, _)| *k == t1).unwrap().1.data[25] = 1;
            control(&m, &subset(&sealed, &ox2), &ox2, 99);
        }
        // Test 12: spoofed trees are refused wherever a tree is read.
        {
            let fake = Pubkey::new_unique();
            let mut sp = s.clone();
            let t1acc = sp.iter().find(|(k, _)| *k == t1).unwrap().1.clone();
            sp.push((fake, t1acc.clone()));
            let fx = open65(fake, t2);
            control(&m, &subset(&sp, &fx), &fx, 61);
            for what in ["id", "bump", "suite"] {
                let mut x = s.clone();
                let d = &mut x.iter_mut().find(|(k, _)| *k == t1).unwrap().1.data;
                match what { "id" => d[20] = 2, "bump" => d[26] = d[26].wrapping_add(1), _ => d[24] = 1 }
                let ox3 = open65(t1, t2);
                let r = exec(&m, &ox3, &subset(&x, &ox3));
                assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(161))", "v7 spoofed tree {what}");
            }
        }
        println!("V7 ROLLOVER DEPOSIT ROWS PASS: op65 CU {open_cu}, sealing crank CU {seal_cu}, append tree 1 CU {k1_cu}");
    }
    // F1 on a clone: lamports, a cranker who is not the payer, a second append, a wrong payer,
    // and a refund once the tree can no longer take the leaf. Not merged into the fixture.
    let mut op53_cu = 0u64;
    let mut op55_cu = 0u64;
    {
        let (pre_s, cm_s) = pre_and_leaf(0xF6, 10_000_000);
        let mut side = dep_accs.clone();
        let pend = crate::notes::pending_pda(&cm_s);
        let seen = crate::notes::seen_pda(&cm_s);
        side.push((pend, Account { lamports: 1, ..Account::default() }));
        side.push((seen, Account { lamports: 1, ..Account::default() }));
        side.push((payer_b, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }));
        let pool_before = side.iter().find(|(k, _)| *k == pool).unwrap().1.lamports;
        let ix = deposit_ix(payer, 10_000_000, &pre_s, &cm_s);
        let mut sub = subset(&side, &ix);
        op53_cu = invoke(&m, &mut sub, &ix, "f1-bind");
        merge(&mut side, sub);
        let pool_mid = side.iter().find(|(k, _)| *k == pool).unwrap().1.lamports;
        assert_eq!(pool_mid, pool_before + 10_000_000, "f1 pool step1");
        assert_eq!(&side.iter().find(|(k, _)| *k == pend).unwrap().1.data[9..45], &cm_s[..], "f1 on-chain leaf");
        assert_eq!(side.iter().find(|(k, _)| *k == pend).unwrap().1.data[77], 0, "self-paid deposit is not relayed");
        // P3a deposit-self-fee: the self-paid bind escrows the Config fee on the pending account.
        let pend_acc = &side.iter().find(|(k, _)| *k == pend).unwrap().1;
        assert_eq!(rd_u64(&pend_acc.data, 114), 100_000, "lifecycle p3a deposit-self-fee");
        assert_eq!(pend_acc.lamports, m.sysvars.rent.minimum_balance(136) + 100_000, "lifecycle p3a deposit-self-fee");
        assert_eq!(rd_u32(&side.iter().find(|(k, _)| *k == notetree_key).unwrap().1.data, 16), 1);
        assert_eq!(side.iter().find(|(k, _)| *k == seen).unwrap().1.owner, program());
        {
            let ix = deposit_ix(payer_b, 10_000_000, &pre_s, &cm_s);
            let r = m.process_instruction(&ix, &subset(&side, &ix));
            assert!(r.raw_result.is_err(), "lifecycle pending payer missing");
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(160))");
            assert_eq!(r.get_account(&pool).unwrap().lamports, pool_mid);
        }
        {
            let rx = refund_ix(payer, &cm_s);
            let r = m.process_instruction(&rx, &subset(&side, &rx));
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(176))", "lifecycle guard 76 missing");
            assert_eq!(r.get_account(&pool).unwrap().lamports, pool_mid, "lifecycle refund open missing");
        }
        {
            let ax = append_ix(payer_b, &cm_s);
            let r = m.process_instruction(&ax, &subset(&side, &ax));
            assert!(r.raw_result.is_err(), "lifecycle append payer missing");
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(160))");
        }
        let pending_lamports = side.iter().find(|(k, _)| *k == pend).unwrap().1.lamports;
        let payer_mid = side.iter().find(|(k, _)| *k == payer).unwrap().1.lamports;
        let float_mid = side.iter().find(|(k, _)| *k == float_key).unwrap().1.clone();
        let ax = append_ix(payer, &cm_s);
        {
            // r28 L2: the r27 six-account self-paid crank (no Float) is refused, and so is the P3a five-account one.
            let mut ax4 = ax.clone();
            ax4.accounts.pop();
            control(&m, &subset(&side, &ax4), &ax4, 60);
            ax4.accounts.pop();
            control(&m, &subset(&side, &ax4), &ax4, 60);
            // A wrong float account is refused.
            let mut axf = ax.clone();
            axf.accounts[4] = AccountMeta::new(payer_b, false);
            control(&m, &subset(&side, &axf), &axf, 47);
        }
        let mut sub = subset(&side, &ax);
        op55_cu = invoke(&m, &mut sub, &ax, "f1-stranger-append");
        merge(&mut side, sub);
        let float_now = &side.iter().find(|(k, _)| *k == float_key).unwrap().1;
        assert_eq!(float_now.lamports, float_mid.lamports + 100_000, "lifecycle p3a deposit-self-fee");
        assert_eq!(rd_u64(&float_now.data, 17), rd_u64(&float_mid.data, 17) + 100_000, "lifecycle p3a deposit-self-fee");
        assert_eq!(side.iter().find(|(k, _)| *k == pool).unwrap().1.lamports, pool_mid, "f1 pool step2");
        assert_eq!(&side.iter().find(|(k, _)| *k == pool).unwrap().1.data[48..84], &cm_s[..]);
        assert_eq!(
            side.iter().find(|(k, _)| *k == payer).unwrap().1.lamports,
            payer_mid + pending_lamports - 100_000,
            "f1 pending rent returned"
        );
        let closed = &side.iter().find(|(k, _)| *k == pend).unwrap().1;
        assert!(closed.data.is_empty() && closed.lamports == 0, "lifecycle pending close missing");
        assert_eq!(rd_u32(&side.iter().find(|(k, _)| *k == notetree_key).unwrap().1.data, 16), 0, "pending deposit counter cleared");
        assert_eq!(side.iter().find(|(k, _)| *k == seen).unwrap().1.owner, program(), "seen marker stays");
        {
            let r = m.process_instruction(&ax, &subset(&side, &ax));
            assert!(r.raw_result.is_err(), "lifecycle append twice missing");
        }
        let (pre_r, cm_r) = pre_and_leaf(0xF7, 10_000_000);
        let pend_r = crate::notes::pending_pda(&cm_r);
        let seen_r = crate::notes::seen_pda(&cm_r);
        side.push((pend_r, Account { lamports: 1, ..Account::default() }));
        side.push((seen_r, Account { lamports: 1, ..Account::default() }));
        let ix = deposit_ix(payer, 10_000_000, &pre_r, &cm_r);
        let mut sub = subset(&side, &ix);
        invoke(&m, &mut sub, &ix, "f1-refund-deposit");
        merge(&mut side, sub);
        let pool_held = side.iter().find(|(k, _)| *k == pool).unwrap().1.lamports;
        let tracked_held = rd_u64(&side.iter().find(|(k, _)| *k == pool).unwrap().1.data, 92);
        let payer_held = side.iter().find(|(k, _)| *k == payer).unwrap().1.lamports;
        let pend_rent = side.iter().find(|(k, _)| *k == pend_r).unwrap().1.lamports;
        wr_u32(&mut side.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, pool_stmt::notetree::TREE_CAPACITY - 1);
        {
            // V7 rollover (CRITICAL-1): the last slot without a next tree. Nothing changes; op 56 is open.
            let ax = append_ix(payer, &cm_r);
            let r = m.process_instruction(&ax, &subset(&side, &ax));
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(194))", "v7 rollover next-tree-missing (crank)");
        }
        let rx = refund_ix(payer, &cm_r);
        let mut sub = subset(&side, &rx);
        invoke(&m, &mut sub, &rx, "f1-refund");
        merge(&mut side, sub);
        assert_eq!(side.iter().find(|(k, _)| *k == pool).unwrap().1.lamports, pool_held - 10_000_000, "f1 refund amount");
        assert_eq!(rd_u64(&side.iter().find(|(k, _)| *k == pool).unwrap().1.data, 92), tracked_held - 10_000_000, "f1 refund tracked");
        assert_eq!(
            side.iter().find(|(k, _)| *k == payer).unwrap().1.lamports,
            payer_held + 10_000_000 + pend_rent,
            "f1 refund payer"
        );
        // P3a refund-self-fee: what came back includes the escrowed fee (pending = rent + fee).
        assert_eq!(pend_rent, m.sysvars.rent.minimum_balance(136) + 100_000, "lifecycle p3a refund-self-fee");
        assert_eq!(rd_u32(&side.iter().find(|(k, _)| *k == notetree_key).unwrap().1.data, 16), 0);
        assert!(side.iter().find(|(k, _)| *k == pend_r).unwrap().1.data.is_empty());
        assert_eq!(side.iter().find(|(k, _)| *k == seen_r).unwrap().1.owner, program());
    }
    // Relayed deposit: an 8th signer pays the pending and seen rent. The note repays that
    // signer's seen rent and 5,000 lamports per counted signature, and 100,000 goes to the float.
    // A 7-account deposit stays the self-paid path above. Account count is the whole distinction.
    // Mollusk debits no signature fee. The numbers below are the program's transfers only.
    {
        let relayer = Pubkey::new_from_array([0x64; 32]);
        let charged = 100_000u64;
        let amount = 10_000_000u64;
        let lam = |s: &[(Pubkey, Account)], key: Pubkey| s.iter().find(|(k, _)| *k == key).unwrap().1.lamports;
        let pack = |s: &[(Pubkey, Account)], ixs: &[Instruction]| {
            let skip = crate::ix_sysvar();
            let mut v = vec![];
            for ix in ixs {
                for meta in &ix.accounts {
                    if meta.pubkey == skip || v.iter().any(|(k, _)| *k == meta.pubkey) {
                        continue;
                    }
                    v.push(
                        s.iter()
                            .find(|(k, _)| *k == meta.pubkey)
                            .cloned()
                            .unwrap_or((meta.pubkey, Account::default())),
                    );
                }
            }
            v
        };
        let dep8 = |rel: Pubkey, pre: &[u8; 36], cm: &[u8; 36]| {
            let mut d = vec![53u8];
            d.extend(amount.to_le_bytes());
            d.extend_from_slice(pre);
            d.extend_from_slice(cm);
            Instruction::new_with_bytes(
                program(),
                &d,
                vec![
                    AccountMeta::new(payer, true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new(notetree_key, false),
                    AccountMeta::new_readonly(config_key, false),
                    AccountMeta::new_readonly(system, false),
                    AccountMeta::new(crate::notes::pending_pda(cm), false),
                    AccountMeta::new(crate::notes::seen_pda(cm), false),
                    AccountMeta::new(rel, true),
                ],
            )
        };
        let app7 = |cm: &[u8; 36]| {
            Instruction::new_with_bytes(
                program(),
                &[55],
                vec![
                    AccountMeta::new(crate::notes::pending_pda(cm), false),
                    AccountMeta::new(pool, false),
                    AccountMeta::new(notetree_key, false),
                    AccountMeta::new(payer, false),
                    AccountMeta::new(relayer, true),
                    AccountMeta::new(float_key, false),
                    AccountMeta::new_readonly(config_key, false),
                    AccountMeta::new(float_key, false),
                    AccountMeta::new_readonly(crate::ix_sysvar(), false),
                ],
            )
        };
        let refund5 = |cm: &[u8; 36]| {
            Instruction::new_with_bytes(
                program(),
                &[56],
                vec![
                    AccountMeta::new(crate::notes::pending_pda(cm), false),
                    AccountMeta::new(pool, false),
                    AccountMeta::new(notetree_key, false),
                    AccountMeta::new(payer, true),
                    AccountMeta::new(relayer, false),
                ],
            )
        };
        let open = |s: &mut Vec<(Pubkey, Account)>, cm: &[u8; 36]| {
            s.push((crate::notes::pending_pda(cm), Account::default()));
            s.push((crate::notes::seen_pda(cm), Account::default()));
        };
        let mut base = dep_accs.clone();
        base.push((float_key, float_acc.clone()));
        base.push((relayer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }));
        // The relayer account has to be a different signer. The same key is a bad deposit, not a relay.
        {
            let (pre, cm) = pre_and_leaf(0xE1, amount);
            let mut s = base.clone();
            open(&mut s, &cm);
            let ix = dep8(payer, &pre, &cm);
            control(&m, &subset(&s, &ix), &ix, 60);
        }
        let (pre, cm) = pre_and_leaf(0xF8, amount);
        let pend = crate::notes::pending_pda(&cm);
        let seen = crate::notes::seen_pda(&cm);
        let mut s = base.clone();
        open(&mut s, &cm);
        let dep0 = lam(&s, payer);
        let rel0 = lam(&s, relayer);
        let pool0 = lam(&s, pool);
        let float0 = lam(&s, float_key);
        let ix = dep8(relayer, &pre, &cm);
        // V7 B2 (reviewer review): the 8-account relayed op 53 is refused while paused, like the 7-account form.
        control(&m, &subset(&v7_paused(&s, 1), &ix), &ix, G_PAUSED);
        let mut sub = subset(&s, &ix);
        invoke(&m, &mut sub, &ix, "relay-bind");
        merge(&mut s, sub);
        let pend_acc = s.iter().find(|(k, _)| *k == pend).unwrap().1.clone();
        let seen_acc = s.iter().find(|(k, _)| *k == seen).unwrap().1.clone();
        let pend_rent = m.sysvars.rent.minimum_balance(pend_acc.data.len());
        let seen_rent = m.sysvars.rent.minimum_balance(seen_acc.data.len());
        let ceiling = seen_rent + 5_000 * 4;
        assert_eq!(pend_acc.data.len(), 136, "relay pending grew");
        assert_eq!(seen_acc.data.len(), 33, "relay seen size");
        assert_eq!(pend_acc.data[77], 1, "relay flag");
        assert_eq!(&pend_acc.data[80..112], relayer.as_ref(), "relay funder");
        assert_eq!(u16::from_le_bytes(pend_acc.data[112..114].try_into().unwrap()), 2, "relay birth count");
        assert_eq!(rd_u64(&pend_acc.data, 114), charged, "relay charged snapshot");
        assert_eq!(rd_u64(&pend_acc.data, 122), ceiling, "relay K ceiling");
        assert_eq!(&seen_acc.data[1..33], payer.as_ref(), "seen records the depositor");
        assert_eq!(lam(&s, pool), pool0 + amount, "relay pool took the note only");
        assert_eq!(lam(&s, pend), pend_rent + charged + ceiling, "relay escrow");
        assert_eq!(lam(&s, seen), seen_rent, "relay seen rent");
        assert_eq!(lam(&s, payer), dep0 - amount - charged - ceiling, "relay depositor escrowed");
        assert_eq!(lam(&s, relayer), rel0 - pend_rent - seen_rent, "relay funder paid both rents");
        assert_eq!(lam(&s, float_key), float0, "relay contribution waits for append");
        assert_eq!(rd_u64(&s.iter().find(|(k, _)| *k == float_key).unwrap().1.data, 17), 0);
        // Four accounts would sweep the escrow to the depositor. That is its own error.
        control(&m, &subset(&s, &append_ix(payer, &cm)), &append_ix(payer, &cm), 79);
        {
            let mut opened = s.clone();
            wr_u32(&mut opened.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, pool_stmt::notetree::TREE_CAPACITY - 1);
            let rx = refund_ix(payer, &cm);
            control(&m, &subset(&opened, &rx), &rx, 79);
        }
        {
            let mut bad = app7(&cm);
            bad.accounts[8].pubkey = Pubkey::new_from_array([0x65; 32]);
            let r = exec(&m, &bad, &subset(&s, &bad));
            assert_eq!(format!("{:?}", r.raw_result), "Err(UnsupportedSysvar)", "lifecycle deposit sysvar missing");
            assert_eq!(r.get_account(&pool).unwrap().lamports, pool0 + amount, "lifecycle deposit sysvar missing");
        }
        let k2 = seen_rent + 15_000;
        let ax = app7(&cm);
        let mut sub = subset(&s, &ax);
        let relay_cu = invoke(&m, &mut sub, &ax, "relay-append");
        merge(&mut s, sub);
        println!("RELAY_DEPOSIT seen_rent={seen_rent} pend_rent={pend_rent} k_sigs3={k2} ceiling={ceiling} charged={charged} append_cu={relay_cu}");
        assert_eq!(lam(&s, relayer), rel0 + 15_000, "lifecycle deposit K missing");
        assert_eq!(lam(&s, payer), dep0 - amount - charged - k2, "lifecycle deposit K missing");
        assert_eq!(lam(&s, pool), pool0 + amount, "lifecycle deposit K missing");
        assert_eq!(lam(&s, float_key), float0 + charged, "lifecycle deposit contrib missing");
        assert_eq!(rd_u64(&s.iter().find(|(k, _)| *k == float_key).unwrap().1.data, 17), charged, "lifecycle deposit contrib missing");
        assert_eq!(lam(&s, seen), seen_rent, "seen rent stays");
        assert!(s.iter().find(|(k, _)| *k == pend).unwrap().1.data.is_empty(), "relay pending closed");
        assert_eq!(rd_u32(&s.iter().find(|(k, _)| *k == notetree_key).unwrap().1.data, 16), 0, "relay pending counter cleared");
        // G10: the cap is 4 signature units. A stored 3 plus this crank's one signature is 4 and pays
        // the whole ceiling. A stored 4 plus one is 5, and op 55 refuses it (Custom 184), so a landed
        // append never leaves a counted signature unpaid. Op 53 itself stores 2.
        {
            let (pre_o, cm_o) = pre_and_leaf(0xF7, amount);
            let pend_o = crate::notes::pending_pda(&cm_o);
            let mut o = base.clone();
            open(&mut o, &cm_o);
            let ix = dep8(relayer, &pre_o, &cm_o);
            let mut sub = subset(&o, &ix);
            invoke(&m, &mut sub, &ix, "relay-over-bind");
            merge(&mut o, sub);
            o.iter_mut().find(|(k, _)| *k == pend_o).unwrap().1.data[112..114].copy_from_slice(&4u16.to_le_bytes());
            let ax = app7(&cm_o);
            control(&m, &subset(&o, &ax), &ax, 84);
        }
        {
            let (pre_c, cm_c) = pre_and_leaf(0xF9, amount);
            let pend_c = crate::notes::pending_pda(&cm_c);
            let mut c = base.clone();
            open(&mut c, &cm_c);
            let dep_c = lam(&c, payer);
            let rel_c = lam(&c, relayer);
            let float_c = lam(&c, float_key);
            let ix = dep8(relayer, &pre_c, &cm_c);
            let mut sub = subset(&c, &ix);
            invoke(&m, &mut sub, &ix, "relay-cap-bind");
            merge(&mut c, sub);
            c.iter_mut().find(|(k, _)| *k == pend_c).unwrap().1.data[112..114].copy_from_slice(&3u16.to_le_bytes());
            let ax = app7(&cm_c);
            let mut sub = subset(&c, &ax);
            invoke(&m, &mut sub, &ax, "deposit cap missing");
            merge(&mut c, sub);
            assert_eq!(lam(&c, relayer), rel_c + 20_000, "lifecycle deposit cap missing");
            assert_eq!(lam(&c, payer), dep_c - amount - charged - ceiling, "lifecycle deposit cap missing");
            assert_eq!(lam(&c, float_key), float_c + charged, "lifecycle deposit cap missing");
        }
        // P4 PG-1 (deposit_note): the same relayed append run inside a CPI adds no signature. The relayer
        // gets the stored two (10,000) instead of 15,000 at top level (relay-append above).
        let saved_cu = m.compute_budget.compute_unit_limit;
        m.compute_budget.compute_unit_limit = 4_000_000;
        {
            let (pre_r, cm_r) = pre_and_leaf(0xC5, amount);
            let mut c = base.clone();
            open(&mut c, &cm_r);
            let rel_c = lam(&c, relayer);
            let ix = dep8(relayer, &pre_r, &cm_r);
            let mut sub = subset(&c, &ix);
            invoke(&m, &mut sub, &ix, "pg1-bind");
            merge(&mut c, sub);
            let rx = relay_ix(&[app7(&cm_r)]);
            let mut sub = subset(&c, &rx);
            invoke(&m, &mut sub, &rx, "pg1-relayed-append");
            merge(&mut c, sub);
            assert_eq!(lam(&c, relayer), rel_c + 10_000, "lifecycle p4 pg1-deposit-note");
        }
        // P4 PG-1 (reviewer F1): a relayed op 53 run by CPI stores 0 signatures (top level stores 2); the later
        // top-level append then pays the relayer only its own transaction's one signature.
        {
            let pend_tx = |s: &[(Pubkey, Account)], k: &Pubkey| rd_u16(&s.iter().find(|(x, _)| x == k).unwrap().1.data, 112);
            let (pre_b, cm_b) = pre_and_leaf(0xC7, amount);
            let pend_b = crate::notes::pending_pda(&cm_b);
            let mut c = base.clone();
            open(&mut c, &cm_b);
            let top = after(&m, &c, &dep8(relayer, &pre_b, &cm_b), "pg1-relayed-birth control");
            assert_eq!(pend_tx(&top, &pend_b), 2, "lifecycle p4 pg1-relayed-birth control");
            let (dep_b, rel_b) = (lam(&c, payer), lam(&c, relayer));
            let rx = relay_ix(&[dep8(relayer, &pre_b, &cm_b)]);
            let mut sub = subset(&c, &rx);
            invoke(&m, &mut sub, &rx, "pg1-relayed-birth");
            merge(&mut c, sub);
            assert_eq!(pend_tx(&c, &pend_b), 0, "lifecycle p4 pg1-relayed-birth");
            let ax = app7(&cm_b);
            let mut sub = subset(&c, &ax);
            invoke(&m, &mut sub, &ax, "pg1-relayed-birth-append");
            merge(&mut c, sub);
            assert_eq!(lam(&c, relayer), rel_b + 5_000, "lifecycle p4 pg1-relayed-birth relayer");
            assert_eq!(lam(&c, payer), dep_b - amount - charged - seen_rent - 5_000, "lifecycle p4 pg1-relayed-birth depositor");
        }
        // P4 PG-1 (reviewer F1): a signed relayed refund run by CPI adds no signatures: the relayer gets the stored two
        // (10,000), not 20,000 as at top level (relay-cancel-signed above), and the depositor gets the rest back.
        {
            let (pre_q, cm_q) = pre_and_leaf(0xC8, amount);
            let mut q = base.clone();
            open(&mut q, &cm_q);
            let (dep_q, rel_q) = (lam(&q, payer), lam(&q, relayer));
            let ix = dep8(relayer, &pre_q, &cm_q);
            let mut sub = subset(&q, &ix);
            invoke(&m, &mut sub, &ix, "pg1-relayed-refund-bind");
            merge(&mut q, sub);
            wr_u32(&mut q.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, pool_stmt::notetree::TREE_CAPACITY - 1);
            let mut inner = refund5(&cm_q);
            inner.accounts[4].is_signer = true;
            let rx = relay_ix(&[inner]);
            let mut sub = subset(&q, &rx);
            invoke(&m, &mut sub, &rx, "pg1-relayed-refund");
            merge(&mut q, sub);
            assert_eq!(lam(&q, relayer), rel_q + 10_000, "lifecycle p4 pg1-relayed-refund relayer");
            assert_eq!(lam(&q, payer), dep_q - seen_rent - 10_000, "lifecycle p4 pg1-relayed-refund depositor");
            assert_eq!(lam(&q, pool), pool0, "lifecycle p4 pg1-relayed-refund pool");
        }
        // P4 PG-1 (reviewer F1): the relayer is a PDA the caller signs for (the lab relay's [b"lab-signer"]); it is not
        // a signer of the outer instruction. Birth by CPI stores 0 and the signed refund by CPI adds 0, so the PDA
        // relayer is paid nothing and the depositor gets back all but the seen rent.
        {
            let (lab, _) = Pubkey::find_program_address(&[b"lab-signer"], &program());
            let (pre_p, cm_p) = pre_and_leaf(0xC9, amount);
            let pend_p = crate::notes::pending_pda(&cm_p);
            let mut p = base.clone();
            p.push((lab, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }));
            open(&mut p, &cm_p);
            let (dep_p, lab_p) = (lam(&p, payer), lam(&p, lab));
            let mut rx = relay_ix(&[dep8(lab, &pre_p, &cm_p)]);
            rx.accounts.iter_mut().filter(|x| x.pubkey == lab).for_each(|x| x.is_signer = false);
            let mut sub = subset(&p, &rx);
            invoke(&m, &mut sub, &rx, "pg1-pda-birth");
            merge(&mut p, sub);
            assert_eq!(rd_u16(&p.iter().find(|(x, _)| *x == pend_p).unwrap().1.data, 112), 0, "lifecycle p4 pg1-pda-birth");
            let lab_mid = lam(&p, lab);
            wr_u32(&mut p.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, pool_stmt::notetree::TREE_CAPACITY - 1);
            let mut inner = refund5(&cm_p);
            inner.accounts[4].pubkey = lab;
            inner.accounts[4].is_signer = true;
            let mut rx = relay_ix(&[inner]);
            rx.accounts.iter_mut().filter(|x| x.pubkey == lab).for_each(|x| x.is_signer = false);
            let mut sub = subset(&p, &rx);
            invoke(&m, &mut sub, &rx, "pg1-pda-refund");
            merge(&mut p, sub);
            assert!(lab_mid < lab_p, "lifecycle p4 pg1-pda-birth relayer funded the pending rent");
            assert_eq!(lam(&p, lab), lab_p, "lifecycle p4 pg1-pda-refund relayer");
            assert_eq!(lam(&p, payer), dep_p - seen_rent, "lifecycle p4 pg1-pda-refund depositor");
            assert_eq!(lam(&p, pool), pool0, "lifecycle p4 pg1-pda-refund pool");
        }
        // P4 (V6 shape, F15): a self-paid op 53 run by CPI, then a top-level op 55. The fee is escrowed
        // on the pending account and credited at the append; the note value is tracked exactly.
        // [The real V6 proposal path is V1/G1's v6-real-deposit; this row uses the lab relay.]
        {
            let (pre_v, cm_v) = pre_and_leaf(0xC6, amount);
            let pend_v = crate::notes::pending_pda(&cm_v);
            let seen_v = crate::notes::seen_pda(&cm_v);
            let mut v = base.clone();
            open(&mut v, &cm_v);
            let (dep_v, pool_v, float_v) = (lam(&v, payer), lam(&v, pool), lam(&v, float_key));
            let tracked_v = rd_u64(&v.iter().find(|(k, _)| *k == pool).unwrap().1.data, 92);
            let rx = relay_ix(&[deposit_ix(payer, amount, &pre_v, &cm_v)]);
            let mut sub = subset(&v, &rx);
            invoke(&m, &mut sub, &rx, "v6-cpi-deposit");
            merge(&mut v, sub);
            let pend_rent = m.sysvars.rent.minimum_balance(136);
            let seen_rent = m.sysvars.rent.minimum_balance(33);
            assert_eq!(lam(&v, pend_v), pend_rent + charged, "lifecycle p4 v6-cpi-deposit escrow");
            assert_eq!(rd_u64(&v.iter().find(|(k, _)| *k == pend_v).unwrap().1.data, 114), charged, "lifecycle p4 v6-cpi-deposit escrow");
            let ax = append_ix(payer, &cm_v);
            let mut sub = subset(&v, &ax);
            invoke(&m, &mut sub, &ax, "v6-cpi-deposit-append");
            merge(&mut v, sub);
            assert_eq!(lam(&v, pool), pool_v + amount, "lifecycle p4 v6-cpi-deposit pool");
            assert_eq!(rd_u64(&v.iter().find(|(k, _)| *k == pool).unwrap().1.data, 92), tracked_v + amount, "lifecycle p4 v6-cpi-deposit tracked");
            assert_eq!(lam(&v, float_key), float_v + charged, "lifecycle p4 v6-cpi-deposit fee");
            assert_eq!(lam(&v, seen_v), seen_rent, "lifecycle p4 v6-cpi-deposit seen");
            assert_eq!(lam(&v, payer), dep_v - amount - charged - seen_rent, "lifecycle p4 v6-cpi-deposit depositor");
        }
        m.compute_budget.compute_unit_limit = saved_cu;
        // Op 53 and op 55 in one transaction: the append sees the deposit and does not add the
        // two signatures again. The chain charges those two signatures once, so K is 10,000.
        // The two Poseidon instructions do not fit in the 1.4M production budget together.
        // The higher limit is only here, so the counter can be observed.
        let saved_cu = m.compute_budget.compute_unit_limit;
        m.compute_budget.compute_unit_limit = 4_000_000;
        {
            let (pre_t, cm_t) = pre_and_leaf(0xFA, amount);
            let mut t = base.clone();
            open(&mut t, &cm_t);
            let dep_t = lam(&t, payer);
            let rel_t = lam(&t, relayer);
            let ix = dep8(relayer, &pre_t, &cm_t);
            let ax = app7(&cm_t);
            let packed = pack(&t, &[ix.clone(), ax.clone()]);
            let r = exec_tx(&m, &[ix, ax], &packed);
            assert!(r.raw_result.is_ok(), "lifecycle same-tx deposit: {:?}", r.raw_result);
            let got = |key: Pubkey| r.resulting_accounts.iter().find(|(k, _)| *k == key).unwrap().1.lamports;
            let k_same = seen_rent + 10_000;
            assert_eq!(got(relayer), rel_t + 10_000, "lifecycle same-tx deposit count");
            assert_eq!(got(payer), dep_t - amount - charged - k_same, "lifecycle same-tx deposit count");
            assert_eq!(got(float_key), float0 + charged, "lifecycle same-tx deposit count");
        }
        // Two appends in one transaction. The crank has one signer. The first note pays its stored
        // two signatures plus that signer (15,000). The second sees the earlier instruction and pays
        // only its stored two (10,000).
        {
            let (pre_a, cm_a) = pre_and_leaf(0xFB, amount);
            let (pre_b, cm_b) = pre_and_leaf(0xFC, amount);
            let mut b = base.clone();
            open(&mut b, &cm_a);
            open(&mut b, &cm_b);
            let dep_b = lam(&b, payer);
            let rel_b = lam(&b, relayer);
            for (pre_i, cm_i) in [(&pre_a, &cm_a), (&pre_b, &cm_b)] {
                let ix = dep8(relayer, pre_i, cm_i);
                let mut sub = subset(&b, &ix);
                invoke(&m, &mut sub, &ix, "relay-batch-bind");
                merge(&mut b, sub);
            }
            let ax_a = app7(&cm_a);
            let ax_b = app7(&cm_b);
            let packed = pack(&b, &[ax_a.clone(), ax_b.clone()]);
            let r = exec_tx(&m, &[ax_a, ax_b], &packed);
            assert!(r.raw_result.is_ok(), "lifecycle batched append count: {:?}", r.raw_result);
            let got = |key: Pubkey| r.resulting_accounts.iter().find(|(k, _)| *k == key).unwrap().1.lamports;
            assert_eq!(got(relayer), rel_b + 25_000, "lifecycle batched append count");
            assert_eq!(got(payer), dep_b - 2 * (amount + charged) - (seen_rent + 15_000) - (seen_rent + 10_000), "lifecycle batched append count");
            assert_eq!(got(float_key), float0 + 2 * charged, "lifecycle batched append count");
        }
        m.compute_budget.compute_unit_limit = saved_cu;
        // Cancel returns the note and the contribution. The relayer is not a signer here, so the
        // escrow pays the two signatures stored at op 53 (10,000) plus the seen rent.
        {
            let (pre_r, cm_r) = pre_and_leaf(0xFD, amount);
            let pend_r = crate::notes::pending_pda(&cm_r);
            let seen_r = crate::notes::seen_pda(&cm_r);
            let mut rside = base.clone();
            open(&mut rside, &cm_r);
            let dep_r = lam(&rside, payer);
            let rel_r = lam(&rside, relayer);
            let float_r = lam(&rside, float_key);
            let ix = dep8(relayer, &pre_r, &cm_r);
            let mut sub = subset(&rside, &ix);
            invoke(&m, &mut sub, &ix, "relay-cancel-bind");
            merge(&mut rside, sub);
            wr_u32(&mut rside.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, pool_stmt::notetree::TREE_CAPACITY - 1);
            let rx = refund5(&cm_r);
            let mut sub = subset(&rside, &rx);
            invoke(&m, &mut sub, &rx, "relay-cancel");
            merge(&mut rside, sub);
            assert_eq!(lam(&rside, pool), pool0, "relay cancel returned the note");
            assert_eq!(lam(&rside, payer), dep_r - seen_rent - 10_000, "relay cancel depositor ate the seen rent");
            assert_eq!(lam(&rside, relayer), rel_r + 10_000, "relay cancel repaid the stored signatures");
            assert_eq!(lam(&rside, float_key), float_r, "relay cancel took no contribution");
            assert_eq!(rd_u64(&rside.iter().find(|(k, _)| *k == float_key).unwrap().1.data, 17), 0, "relay cancel took no contribution");
            assert!(rside.iter().find(|(k, _)| *k == pend_r).unwrap().1.data.is_empty(), "relay cancel closed pending");
            assert_eq!(rside.iter().find(|(k, _)| *k == seen_r).unwrap().1.owner, program(), "relay cancel seen stays");
            assert_eq!(&rside.iter().find(|(k, _)| *k == seen_r).unwrap().1.data[1..33], payer.as_ref());
        }
        // The relayer signs the cancel, so this transaction's two signatures are added. Stored 2
        // plus these 2 is the cap of 4, which is the whole 20,000 fee budget. Mollusk still
        // debits nothing; on a chain this is the case that brings the fee payer back to zero.
        {
            let (pre_q, cm_q) = pre_and_leaf(0xE2, amount);
            let mut qside = base.clone();
            open(&mut qside, &cm_q);
            let dep_q = lam(&qside, payer);
            let rel_q = lam(&qside, relayer);
            let float_q = lam(&qside, float_key);
            let ix = dep8(relayer, &pre_q, &cm_q);
            let mut sub = subset(&qside, &ix);
            invoke(&m, &mut sub, &ix, "relay-cancel-sign-bind");
            merge(&mut qside, sub);
            wr_u32(&mut qside.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, pool_stmt::notetree::TREE_CAPACITY - 1);
            let mut rx = refund5(&cm_q);
            rx.accounts[4].is_signer = true;
            let mut sub = subset(&qside, &rx);
            invoke(&m, &mut sub, &rx, "relay-cancel-signed");
            merge(&mut qside, sub);
            assert_eq!(lam(&qside, payer), dep_q - seen_rent - 20_000, "relay cancel signed repaid the cap");
            assert_eq!(lam(&qside, relayer), rel_q + 20_000, "relay cancel signed repaid the cap");
            assert_eq!(lam(&qside, float_key), float_q, "relay cancel signed took no contribution");
            assert_eq!(lam(&qside, pool), pool0, "relay cancel signed returned the note");
        }
        // A self-paid pending refuses the 7-account crank. The flag is still 0; the other accounts match.
        {
            let (pre_s, cm_s) = pre_and_leaf(0xFE, amount);
            let pend_s = crate::notes::pending_pda(&cm_s);
            let mut sp = dep_accs.clone();
            sp.push((pend_s, Account { lamports: 1, ..Account::default() }));
            sp.push((crate::notes::seen_pda(&cm_s), Account { lamports: 1, ..Account::default() }));
            sp.push((float_key, float_acc.clone()));
            sp.push((relayer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }));
            let ix = deposit_ix(payer, amount, &pre_s, &cm_s);
            let mut sub = subset(&sp, &ix);
            invoke(&m, &mut sub, &ix, "self-paid-for-reject");
            merge(&mut sp, sub);
            assert_eq!(sp.iter().find(|(k, _)| *k == pend_s).unwrap().1.data[77], 0);
            let ax = app7(&cm_s);
            let r = exec(&m, &ax, &subset(&sp, &ax));
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(160))", "self-paid append rejected the relay crank");
        }
    }
    // User A deposits (index 0) and User B deposits (index 1)
    let mut deposit_cu_max = 0u64;
    let mut deposited_total = 0u64;
    for (idx, (pre, cm, amt)) in deposit_bound.iter().enumerate() {
        let who = if idx == 0 { payer } else { payer_b };
        if !dep_accs.iter().any(|(k, _)| *k == who) {
            dep_accs.push((who, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }));
        }
        let pend = crate::notes::pending_pda(cm);
        if !dep_accs.iter().any(|(k, _)| *k == pend) {
            dep_accs.push((pend, Account { lamports: 1, ..Account::default() }));
        }
        let seen = crate::notes::seen_pda(cm);
        if !dep_accs.iter().any(|(k, _)| *k == seen) {
            dep_accs.push((seen, Account { lamports: 1, ..Account::default() }));
        }
        let pool_before_note = dep_accs[1].1.lamports;
        let ix = deposit_ix(who, *amt, pre, cm);
        let mut sub = subset(&dep_accs, &ix);
        let bind_cu = invoke(&m, &mut sub, &ix, &format!("deposit-{idx}-bind"));
        merge(&mut dep_accs, sub);
        assert_eq!(dep_accs[1].1.lamports, pool_before_note + *amt, "f1 pool step1");
        if idx == 0 {
            let again = deposit_ix(who, *amt, pre, cm);
            unchanged(&m, &subset(&dep_accs, &again), &again, "deposit-0-retry");
            let mut other = dep_accs.clone();
            if !other.iter().any(|(k, _)| *k == payer_b) {
                other.push((payer_b, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }));
            }
            let ixb = deposit_ix(payer_b, *amt, pre, cm);
            let r = m.process_instruction(&ixb, &subset(&other, &ixb));
            assert!(r.raw_result.is_err(), "lifecycle pending payer missing");
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(160))");
        }
        let ax = append_ix(who, cm);
        let mut sub = subset(&dep_accs, &ax);
        let used = invoke(&m, &mut sub, &ax, &format!("deposit-{idx}-append"));
        merge(&mut dep_accs, sub);
        assert_eq!(dep_accs[1].1.lamports, pool_before_note + *amt, "f1 pool step2");
        op53_cu = op53_cu.max(bind_cu);
        op55_cu = op55_cu.max(used);
        deposit_cu_max = deposit_cu_max.max(bind_cu).max(used);
        deposited_total += *amt;
        cu.push(used);
        assert_eq!(&dep_accs[1].1.data[48..84], cm, "appended leaf is the computed commitment");
        assert_eq!(rd_u32(&dep_accs[2].1.data, 16), 0, "pending deposit counter cleared");
    }
    pool_acc = dep_accs[1].1.clone();
    notetree_acc = dep_accs[2].1.clone();
    assert_eq!(pool_acc.lamports, pool_min + deposited_total, "pool lamports after real deposits");
    assert_eq!(rd_u64(&pool_acc.data, 92), deposited_total, "tracked counts real deposits");
    assert_eq!(rd_u32(&notetree_acc.data, 4), deposit_leaves.len() as u32, "notetree next_index matches deposits");
    assert_bucket_counters_stay_zero(&notetree_acc.data);
    assert_eq!(rd_u64(&pool_acc.data, 84), deposit_leaves.len() as u64, "pool crowd counter matches deposits");
    assert_eq!(&pool_acc.data[4..40], &root[..], "LIVE on-chain NoteTree root MUST match proof root!");
    if let Some((pre0, cm0, amt0)) = deposit_bound.first() {
        let again = deposit_ix(payer, *amt0, pre0, cm0);
        unchanged(&m, &subset(&dep_accs, &again), &again, "f1-stale-retry");
        let ixb = deposit_ix(payer_b, *amt0, pre0, cm0);
        let r = m.process_instruction(&ixb, &subset(&dep_accs, &ixb));
        assert!(r.raw_result.is_err(), "lifecycle seen payer missing");
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(160))");
        assert_eq!(r.get_account(&pool).unwrap().lamports, pool_acc.lamports, "stale retry must not transfer");
    }
    println!("F1_CU op53={op53_cu} op55={op55_cu} vault_cpi=not_built");

    // Guard 62 (G_VALUE_CAP): deposit exceeding value_cap (2.0 SOL) is blocked!
    {
        let room = value_cap - deposited_total;
        let (cap_pre, cap_cm) = pre_and_leaf(0xEE, room + 1);
        control(&m, &subset(&dep_accs, &deposit_ix(payer, room + 1, &cap_pre, &cap_cm)), &deposit_ix(payer, room + 1, &cap_pre, &cap_cm), 62);
    }
    // One donated lamport must not consume the value cap. Headroom is exactly the minimum
    // deposit: the old lamports check would reject it, and the tracked check accepts it.
    // Op 62 then migrates that lamport, with the float left at rent so only the donation moves.
    {
        let min_dep = 10_000_000u64;
        let float_min = m.sysvars.rent.minimum_balance(FLOAT_BYTES);
        let mut side = dep_accs.clone();
        side[1].1.lamports += 1;
        assert_eq!(rd_u64(&side[1].1.data, 92), deposited_total, "a donation does not change tracked");
        let new_cap = deposited_total + min_dep;
        let mut lower = vec![50, 0];
        lower.extend(new_cap.to_le_bytes());
        let lower_ix = Instruction::new_with_bytes(
            program(),
            &lower,
            vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(gov_vault, true)],
        );
        let mut sub = subset(&side, &lower_ix);
        invoke(&m, &mut sub, &lower_ix, "cap-room-min-deposit");
        merge(&mut side, sub);
        let (pre, cm) = pre_and_leaf(0xEF, min_dep);
        side.push((crate::notes::pending_pda(&cm), Account { lamports: 1, ..Account::default() }));
        side.push((crate::notes::seen_pda(&cm), Account { lamports: 1, ..Account::default() }));
        let ix = deposit_ix(payer, min_dep, &pre, &cm);
        let mut sub = subset(&side, &ix);
        invoke(&m, &mut sub, &ix, "deposit-despite-donation");
        merge(&mut side, sub);
        let tracked = deposited_total + min_dep;
        assert_eq!(rd_u64(&side[1].1.data, 92), tracked, "tracked counts the minimum deposit");
        assert_eq!(side[1].1.lamports, pool_min + tracked + 1, "the donation stays above tracked");
        let dest = Pubkey::new_from_array([0xD7; 32]);
        let mut mig = vec![
            (config_key, side[3].1.clone()),
            (float_key, float_acc.clone()),
            (gov_vault, Account::default()),
            (dest, Account { lamports: 1_000_000, ..acct(vec![], Pubkey::default()) }),
            (pool, side[1].1.clone()),
        ];
        mig[1].1.lamports = float_min;
        wr_u64(&mut mig[1].1.data, 1, 0);
        wr_u64(&mut mig[1].1.data, 9, 0);
        wr_u64(&mut mig[1].1.data, 17, 0);
        let mig_ix = |action: u8, n: usize| -> Instruction {
            let mut metas = vec![
                AccountMeta::new(config_key, false),
                AccountMeta::new(float_key, false),
                AccountMeta::new_readonly(gov_vault, true),
                AccountMeta::new(dest, false),
            ];
            if n == 5 { metas.push(AccountMeta::new(pool, false)); }
            Instruction::new_with_bytes(program(), &[62, action], metas)
        };
        control(&m, &subset(&mig, &mig_ix(0, 4)), &mig_ix(0, 4), 52);
        let ts = m.sysvars.clock.unix_timestamp;
        let ix = mig_ix(0, 5);
        let mut sub = subset(&mig, &ix);
        invoke(&m, &mut sub, &ix, "surplus-schedule");
        merge(&mut mig, sub);
        assert_eq!(mig[4].1.lamports, pool_min + tracked + 1, "scheduling does not take the donation");
        m.sysvars.clock.unix_timestamp = ts + CAP_TIMELOCK_SECS;
        let ix = mig_ix(1, 5);
        let mut sub = subset(&mig, &ix);
        invoke(&m, &mut sub, &ix, "pool surplus missing");
        merge(&mut mig, sub);
        assert_eq!(mig[3].1.lamports, 1_000_001, "lifecycle pool surplus missing");
        assert_eq!(mig[4].1.lamports, pool_min + tracked, "lifecycle pool surplus missing");
        assert_eq!(rd_u64(&mig[4].1.data, 92), tracked, "lifecycle pool surplus missing");
        assert_eq!(mig[1].1.lamports, float_min, "lifecycle pool surplus missing");
        m.sysvars.clock.unix_timestamp = ts;
    }

    // ---- V7 B2 (DESIGN-V7 3.2, owner 12-10 scope): the entry pause, op 57 pause and op 58 unpause by the governance
    // vault, on copies of the deposit store (main flow unchanged). Signers, the deposit refusal, byte diff of every
    // pause op, the pending-deposit exits (op 55 append, op 56 refund, op 48 float top-up) landing while paused, no
    // expiry, unpause. The exit rows of the rest of the suite run paused through the shadow in `invoke`.
    {
        let ts = m.sysvars.clock.unix_timestamp;
        let mut side = dep_accs.clone();
        for k in [stranger, gov_vault] {
            if !side.iter().any(|(x, _)| *x == k) { side.push((k, Account { lamports: 1_000_000_000, ..acct(vec![], Pubkey::default()) })); }
        }
        let ctl = |m: &Mollusk, s: &[(Pubkey, Account)], ix: &Instruction, id: u32| control(m, &subset(s, ix), ix, id);
        // Two pending deposits made before the pause: one is appended while paused, the other refunded.
        let pend_dep = |s: &mut Vec<(Pubkey, Account)>, seed: u8| -> [u8; 36] {
            let (pre, cm) = pre_and_leaf(seed, 10_000_000);
            s.push((crate::notes::pending_pda(&cm), Account { lamports: 1, ..Account::default() }));
            s.push((crate::notes::seen_pda(&cm), Account { lamports: 1, ..Account::default() }));
            let ix = deposit_ix(payer, 10_000_000, &pre, &cm);
            let mut sub = subset(s, &ix);
            invoke(&m, &mut sub, &ix, &format!("v7-pre-pause-deposit-{seed:x}"));
            merge(s, sub);
            cm
        };
        let cm_app = pend_dep(&mut side, 0xD1);
        let cm_ref = pend_dep(&mut side, 0xD2);
        let fresh_dep = |s: &mut Vec<(Pubkey, Account)>, seed: u8| -> Instruction {
            let (pre, cm) = pre_and_leaf(seed, 10_000_000);
            for k in [crate::notes::pending_pda(&cm), crate::notes::seen_pda(&cm)] {
                if !s.iter().any(|(x, _)| *x == k) { s.push((k, Account { lamports: 1, ..Account::default() })); }
            }
            deposit_ix(payer, 10_000_000, &pre, &cm)
        };
        assert!(v7_cfg_tail_zero(&side), "v7 config pause byte starts zero");
        // Signers and shape, for both ops: only the governance vault, signing, with exactly [config, governance] and
        // the op byte alone; a read-only or substitute Config is refused before any write.
        let fake = Pubkey::new_from_array([0xCF; 32]);
        let mut with_fake = side.clone();
        let cfg_copy = with_fake.iter().find(|(k, _)| *k == config_key).unwrap().1.clone();
        with_fake.push((fake, cfg_copy));
        for (op, base) in [(57u8, 0u8), (58, 1)] {
            let s0 = v7_paused(&side, base);
            for (who, signs) in [(stranger, true), (gov_vault, false), (Pubkey::default(), true), (payer, true)] {
                ctl(&m, &s0, &v7_ix(op, who, signs), 51);
            }
            let mut long = v7_ix(op, gov_vault, true);
            long.data.push(0);
            ctl(&m, &s0, &long, 52);
            let mut three = v7_ix(op, gov_vault, true);
            three.accounts.push(AccountMeta::new_readonly(stranger, false));
            ctl(&m, &s0, &three, 52);
            let mut one = v7_ix(op, gov_vault, true);
            one.accounts.pop();
            ctl(&m, &s0, &one, 52);
            let mut ro = v7_ix(op, gov_vault, true);
            ro.accounts[0].is_writable = false;
            ctl(&m, &s0, &ro, 48);
            let mut f = v7_ix(op, gov_vault, true);
            f.accounts[0].pubkey = fake;
            ctl(&m, &v7_paused(&with_fake, base), &f, 48);
            // reviewer review: the pause ops return before the dispatcher's fallthrough into the proof machine. A pause
            // call shaped like a proof-machine call (65 bytes, 14 accounts) is the pause's 152, not the machine's 101.
            let mut pm = v7_ix(op, gov_vault, true);
            pm.data.resize(65, 0);
            for i in 0..12u8 { pm.accounts.push(AccountMeta::new(Pubkey::new_from_array([0xA0 + i; 32]), false)); }
            let mut sp = s0.clone();
            for am in &pm.accounts[2..] { sp.push((am.pubkey, Account { lamports: 1, ..Account::default() })); }
            ctl(&m, &sp, &pm, 52);
            ctl(&m, &s0, &Instruction::new_with_bytes(program(), &[op], vec![]), 52);
        }
        // Not paused: a fresh deposit is admitted.
        {
            let mut c = side.clone();
            let ix = fresh_dep(&mut c, 0xD3);
            let mut sub = subset(&c, &ix);
            invoke(&m, &mut sub, &ix, "v7-deposit-open");
        }
        v7_step(&m, &mut side, &v7_ix(57, gov_vault, true), "v7-pause");
        assert_eq!(v7_byte(&side), 1, "v7 pause writes 1");
        // Paused: a fresh deposit is refused and moves nothing, now and ten years on (no expiry).
        let pool_lam = side.iter().find(|(k, _)| *k == pool).unwrap().1.lamports;
        for at in [ts, ts + 10 * 365 * 86_400] {
            m.sysvars.clock.unix_timestamp = at;
            let mut c = side.clone();
            let ix = fresh_dep(&mut c, 0xD3);
            let r = exec(&m, &ix, &subset(&c, &ix));
            assert_eq!(format!("{:?}", r.raw_result), format!("Err(Custom({}))", 100 + G_PAUSED), "lifecycle guard {G_PAUSED} missing");
            assert_eq!(r.get_account(&pool).unwrap().lamports, pool_lam, "v7 paused deposit moved the pool");
        }
        m.sysvars.clock.unix_timestamp = ts;
        // Any nonzero byte counts as paused (only 0 and 1 are written; the reading fails closed).
        {
            let mut c = v7_paused(&side, 2);
            let ix = fresh_dep(&mut c, 0xD3);
            control(&m, &subset(&c, &ix), &ix, G_PAUSED);
        }
        // Pausing a paused pool lands and changes nothing.
        v7_step(&m, &mut side, &v7_ix(57, gov_vault, true), "v7-pause-again");
        assert_eq!(v7_byte(&side), 1);
        // A retry of a deposit that already landed admits nothing and still answers Ok while paused.
        {
            let (pre, cm) = pre_and_leaf(0xD1, 10_000_000);
            assert_eq!(cm, cm_app);
            let again = deposit_ix(payer, 10_000_000, &pre, &cm);
            unchanged(&m, &subset(&side, &again), &again, "v7-paused-deposit-retry");
        }
        // T2.3 pending-deposit exits while paused: append (op 55), refund (op 56, tree full), float top-up (op 48).
        {
            let ax = append_ix(payer, &cm_app);
            let n0 = rd_u32(&side.iter().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4);
            let mut sub = subset(&side, &ax);
            invoke(&m, &mut sub, &ax, "v7-paused-append");
            merge(&mut side, sub);
            assert_eq!(rd_u32(&side.iter().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4), n0 + 1, "v7 paused append lands");
            let mut full = side.clone();
            wr_u32(&mut full.iter_mut().find(|(k, _)| *k == notetree_key).unwrap().1.data, 4, pool_stmt::notetree::TREE_CAPACITY - 1);
            let rx = refund_ix(payer, &cm_ref);
            let p0 = full.iter().find(|(k, _)| *k == payer).unwrap().1.lamports;
            let mut sub = subset(&full, &rx);
            invoke(&m, &mut sub, &rx, "v7-paused-refund");
            merge(&mut full, sub);
            assert!(full.iter().find(|(k, _)| *k == payer).unwrap().1.lamports >= p0 + 10_000_000, "v7 paused refund pays back");
            let mut tf = vec![48];
            tf.extend(777u64.to_le_bytes());
            let tix = Instruction::new_with_bytes(program(), &tf, vec![AccountMeta::new(stranger, true), AccountMeta::new(float_key, false), AccountMeta::new_readonly(system, false)]);
            let c = side.clone();
            let mut sub = subset(&c, &tix);
            invoke(&m, &mut sub, &tix, "v7-paused-float-topup");
        }
        // Unpause: effective in the same second; a deposit is admitted; unpausing an open pool changes nothing; and the
        // pool pauses again.
        v7_step(&m, &mut side, &v7_ix(58, gov_vault, true), "v7-unpause");
        assert_eq!(v7_byte(&side), 0, "v7 unpause writes 0");
        {
            let mut c = side.clone();
            let ix = fresh_dep(&mut c, 0xD5);
            let mut sub = subset(&c, &ix);
            invoke(&m, &mut sub, &ix, "v7-deposit-after-unpause");
        }
        v7_step(&m, &mut side, &v7_ix(58, gov_vault, true), "v7-unpause-open");
        assert_eq!(v7_byte(&side), 0);
        v7_step(&m, &mut side, &v7_ix(57, gov_vault, true), "v7-repause");
        {
            let mut c = side.clone();
            let ix = fresh_dep(&mut c, 0xD6);
            control(&m, &subset(&c, &ix), &ix, G_PAUSED);
        }
        // V7 7.7 op 66: set the fee wallet. Governance only, 33 bytes, [config, governance] for zero and
        // [config, governance, proposed wallet] otherwise (r28 L1); the wallet must be that address, System-owned,
        // data-less and on the curve, so the program, its singleton PDAs, sessions and trees k >= 1 are refused;
        // only Config bytes 181..213 change; zero returns fees to the Float.
        {
            let fee_ix66 = |signer: Pubkey, signs: bool, dest: &[u8]| {
                let mut d = vec![66u8];
                d.extend_from_slice(dest);
                let mut metas = vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(signer, signs)];
                if dest.len() == 32 && dest.iter().any(|&b| b != 0) { metas.push(AccountMeta::new_readonly(Pubkey::try_from(dest).unwrap(), false)); }
                Instruction::new_with_bytes(program(), &d, metas)
            };
            let wallet = on_curve_key(b"v7-op66-wallet");
            let wallet2 = on_curve_key(b"v7-op66-wallet-2");
            let s0 = side.clone();
            for (who, signs) in [(stranger, true), (gov_vault, false), (payer, true)] {
                ctl(&m, &s0, &fee_ix66(who, signs, wallet.as_ref()), 51);
            }
            ctl(&m, &s0, &fee_ix66(gov_vault, true, &wallet.as_ref()[..31]), 52);
            let mut long = fee_ix66(gov_vault, true, wallet.as_ref());
            long.data.push(0);
            ctl(&m, &s0, &long, 52);
            let mut four = fee_ix66(gov_vault, true, wallet.as_ref());
            four.accounts.push(AccountMeta::new_readonly(stranger, false));
            ctl(&m, &s0, &four, 52);
            let mut two = fee_ix66(gov_vault, true, wallet.as_ref());
            two.accounts.pop();
            ctl(&m, &s0, &two, 52);
            let mut zero3 = fee_ix66(gov_vault, true, &[0u8; 32]);
            zero3.accounts.push(AccountMeta::new_readonly(wallet, false));
            ctl(&m, &s0, &zero3, 52);
            let mut ro = fee_ix66(gov_vault, true, wallet.as_ref());
            ro.accounts[0].is_writable = false;
            ctl(&m, &s0, &ro, 48);
            let mut f = fee_ix66(gov_vault, true, wallet.as_ref());
            f.accounts[0].pubkey = fake;
            ctl(&m, &with_fake, &f, 48);
            for seed in [&b"pool-r4"[..], b"config-r4", b"float-r4", b"notetree-r4"] {
                let k = Pubkey::find_program_address(&[seed], &program()).0;
                ctl(&m, &s0, &fee_ix66(gov_vault, true, k.as_ref()), 98);
            }
            ctl(&m, &s0, &fee_ix66(gov_vault, true, program().as_ref()), 98);
            ctl(&m, &s0, &fee_ix66(gov_vault, true, crate::ix_sysvar().as_ref()), 98);
            let set = |s: &mut Vec<(Pubkey, Account)>, dest: &[u8], label: &str| {
                let before = s.clone();
                let ix = fee_ix66(gov_vault, true, dest);
                let mut sub = subset(s, &ix);
                invoke(&m, &mut sub, &ix, label);
                merge(s, sub);
                for (k, a) in s.iter() {
                    let b = &before.iter().find(|(x, _)| x == k).unwrap().1;
                    assert_eq!(a.lamports, b.lamports, "v7 op66 {label}: lamports of {k}");
                    if *k != config_key { assert_eq!(a, b, "v7 op66 {label}: account {k} changed"); }
                }
                let (c0, c1) = (&before.iter().find(|(x, _)| *x == config_key).unwrap().1.data, &s.iter().find(|(x, _)| *x == config_key).unwrap().1.data);
                for i in 0..c0.len() {
                    if !(FEE_DEST_OFF..FEE_DEST_OFF + 32).contains(&i) { assert_eq!(c0[i], c1[i], "v7 op66 {label}: config byte {i}"); }
                }
                assert_eq!(&c1[FEE_DEST_OFF..FEE_DEST_OFF + 32], dest, "v7 op66 {label}: fee_dest");
            };
            let mut s1 = s0.clone();
            set(&mut s1, wallet.as_ref(), "v7-fee-dest-set");
            set(&mut s1, wallet2.as_ref(), "v7-fee-dest-change");
            set(&mut s1, &[0u8; 32], "v7-fee-dest-clear");
            // op66_rejects_session_and_rollover_tree_destinations (r28 L1): program-owned or off-curve destinations,
            // live or not yet created, are refused; wallet (empty or funded) and zero controls pass.
            {
                let mut s3 = s0.clone();
                let session = Pubkey::find_program_address(&[b"r4", payer.as_ref(), &[7u8; 32], b"session"], &program()).0;
                let session_new = Pubkey::find_program_address(&[b"r4", payer.as_ref(), &[8u8; 32], b"session"], &program()).0;
                let (t1, _) = Pubkey::find_program_address(&[b"notetree-r4", &1u32.to_le_bytes()], &program());
                let (t2, _) = Pubkey::find_program_address(&[b"notetree-r4", &2u32.to_le_bytes()], &program());
                let nt = s3.iter().find(|(k, _)| *k == notetree_key).unwrap().1.clone();
                let owned_other = on_curve_key(b"v7-op66-owned-by-program");
                let with_data = on_curve_key(b"v7-op66-system-with-data");
                s3.push((session, Account { lamports: 5_000_000, ..acct(vec![1u8; 200], program()) }));
                s3.push((t1, nt.clone()));
                s3.push((owned_other, Account { lamports: 5_000_000, ..acct(vec![], program()) }));
                s3.push((with_data, Account { lamports: 5_000_000, ..acct(vec![0u8; 8], Pubkey::default()) }));
                s3.push((wallet2, Account { lamports: 3_000_000_000, ..acct(vec![], Pubkey::default()) }));
                for (k, why) in [(session, "live session"), (session_new, "session not yet created"), (t1, "tree 1"), (t2, "tree 2 not yet opened"),
                    (crate::notes::pending_pda(&cm_ref), "pending PDA"), (owned_other, "on-curve, program-owned"), (with_data, "on-curve, System-owned with data")] {
                    assert!(!k.is_on_curve() || why.starts_with("on-curve"), "op66 fixture {why}");
                    let r = exec(&m, &fee_ix66(gov_vault, true, k.as_ref()), &subset(&s3, &fee_ix66(gov_vault, true, k.as_ref())));
                    assert_eq!(format!("{:?}", r.raw_result), format!("Err(Custom({}))", 100 + G_FEE_DEST), "op66_rejects_session_and_rollover_tree_destinations: {why}");
                }
                let mut swapped = fee_ix66(gov_vault, true, wallet.as_ref());
                swapped.accounts[2].pubkey = wallet2;
                ctl(&m, &s3, &swapped, G_FEE_DEST);
                set(&mut s3, wallet.as_ref(), "v7-fee-dest-empty-wallet");
                set(&mut s3, wallet2.as_ref(), "v7-fee-dest-funded-wallet");
                set(&mut s3, &[0u8; 32], "v7-fee-dest-zero");
                println!("op66_rejects_session_and_rollover_tree_destinations PASS: live/new session, tree 1, tree 2 (unopened), pending, program-owned and data-holding on-curve accounts, swapped wallet refused (198); empty wallet, funded wallet, zero accepted");
            }
            // Effective at once: with a wallet set, the self-paid append of a pending deposit pays that wallet, and
            // the Float (passed instead) is refused.
            let mut s2 = s0.clone();
            set(&mut s2, wallet.as_ref(), "v7-fee-dest-set-for-append");
            s2.push((wallet, Account { lamports: 1_000_000_000, ..acct(vec![], Pubkey::default()) }));
            let lam = |s: &[(Pubkey, Account)], k: Pubkey| s.iter().find(|(x, _)| *x == k).unwrap().1.lamports;
            let ax = append_ix(payer, &cm_ref);
            ctl(&m, &s2, &ax, 98);
            let fee = lam(&after(&m, &s0, &ax, "v7-fee-dest-legacy-append"), float_key) - lam(&s0, float_key);
            assert!(fee > 0, "v7 op66 legacy append pays a fee");
            let mut axw = ax.clone();
            axw.accounts[4] = AccountMeta::new(wallet, false);
            let float_before = lam(&s2, float_key);
            let mut sub = subset(&s2, &axw);
            invoke(&m, &mut sub, &axw, "v7-fee-dest-append");
            merge(&mut s2, sub);
            assert_eq!(lam(&s2, wallet), 1_000_000_000 + fee, "v7 op66 append pays the wallet");
            assert_eq!(lam(&s2, float_key), float_before, "v7 op66 append leaves the float");
            println!("V7 FEE DEST ROWS PASS: op 66 governance-only (51/52/48 rows), account count by zero/nonzero (52), program and singleton PDAs refused (198), byte diff, set/change/clear, append pays the set wallet at once and refuses the Float (198)");
        }
        // V7 r4 op 67 (DESIGN-HANDOVER-SIMPLE.md, owner 12-13: "we could do it one at a time"): an ordinary proposal of
        // the governance vault hands the pool's governance to another live layout-5 vault, and clears every pending
        // schedule. Only Config [8..40] and the schedule bytes change; after it the old vault is refused and the new
        // one governs.
        {
            let vault_pid = Pubkey::from_str_const("71ZhJnYa2V9BjyRaokmz98Nw6io5kpHQ4pUz9Lsy8bRK");
            // A layout-5 vault config as the vault program writes it: (config address, its account, its vault).
            let vault_cfg = |id: [u8; 32]| {
                let (cfg, bump) = Pubkey::find_program_address(&[&id], &vault_pid);
                let (vault, vbump) = Pubkey::find_program_address(&[cfg.as_ref(), b"vault"], &vault_pid);
                let mut d = vec![0u8; 5120];
                d[..4].copy_from_slice(&[1, 5, bump, vbump]);
                d[32..64].copy_from_slice(&id);
                d[64..96].copy_from_slice(vault.as_ref());
                (cfg, acct(d, vault_pid), vault)
            };
            let (b_cfg, b_acc, new_gov) = vault_cfg([0x78; 32]);
            let (c_cfg, c_acc, third) = vault_cfg([0x7b; 32]);
            let gov67 = |signer: Pubkey, signs: bool, who: &[u8; 32], dest: Pubkey| {
                Instruction::new_with_bytes(program(), &[&[67u8][..], who].concat(), vec![
                    AccountMeta::new(config_key, false),
                    AccountMeta::new_readonly(signer, signs),
                    AccountMeta::new_readonly(dest, false),
                ])
            };
            let put = |s: &mut Vec<(Pubkey, Account)>, k: Pubkey, a: Account| match s.iter_mut().find(|(x, _)| *x == k) {
                Some(slot) => slot.1 = a,
                None => s.push((k, a)),
            };
            let cfg_of = |s: &[(Pubkey, Account)]| s.iter().find(|(k, _)| *k == config_key).unwrap().1.data.clone();
            // Every pending schedule op 67 clears: cap + eta, float target / suite / queries / cache + etas,
            // contribution + eta, the move kind (byte 1) + dest + eta, deadline + eta, the r3 offer slot.
            let cleared = |i: usize| {
                i == 1 || (56..72).contains(&i) || (76..104).contains(&i) || (112..128).contains(&i) || (128..168).contains(&i)
                    || (170..180).contains(&i) || (PENDING_GOV_OFF..PENDING_GOV_OFF + 32).contains(&i)
            };
            let step = |s: &mut Vec<(Pubkey, Account)>, ix: &Instruction, label: &str| {
                let before = cfg_of(s);
                let mut sub = subset(s, ix);
                invoke(&m, &mut sub, ix, label);
                merge(s, sub);
                let after = cfg_of(s);
                for i in 0..256 {
                    if cleared(i) {
                        assert_eq!(after[i], 0, "op67 {label}: PENDING CLEARED byte {i}");
                    } else if !(8..40).contains(&i) {
                        assert_eq!(before[i], after[i], "op67 {label}: config byte {i}");
                    }
                }
            };
            let (nb, zero) = (new_gov.to_bytes(), [0u8; 32]);
            let mut s = side.clone();
            assert_eq!(&cfg_of(&s)[8..40], gov_vault.as_ref(), "op67 fixture: the governance vault");
            put(&mut s, b_cfg, b_acc.clone());
            put(&mut s, c_cfg, c_acc);
            // Pending schedules the old vault left waiting.
            {
                let c = &mut s.iter_mut().find(|(k, _)| *k == config_key).unwrap().1.data;
                c[1] = 51;
                for i in 0..256 { if cleared(i) && i != 1 { c[i] = 0xA5; } }
            }
            ctl(&m, &s, &gov67(stranger, true, &nb, b_cfg), 51);
            ctl(&m, &s, &gov67(gov_vault, false, &nb, b_cfg), 51);
            ctl(&m, &s, &gov67(new_gov, true, &nb, b_cfg), 51);
            ctl(&m, &s, &gov67(gov_vault, true, &gov_vault.to_bytes(), b_cfg), 52); // SELF
            let mut short = gov67(gov_vault, true, &nb, b_cfg);
            short.data.pop();
            ctl(&m, &s, &short, 52);
            let mut long = gov67(gov_vault, true, &nb, b_cfg);
            long.data.push(0);
            ctl(&m, &s, &long, 52);
            let mut two = gov67(gov_vault, true, &nb, b_cfg);
            two.accounts.pop();
            ctl(&m, &s, &two, 52);
            let mut four = gov67(gov_vault, true, &nb, b_cfg);
            four.accounts.push(AccountMeta::new_readonly(stranger, false));
            ctl(&m, &s, &four, 52);
            let mut ro = gov67(gov_vault, true, &nb, b_cfg);
            ro.accounts[0] = AccountMeta::new_readonly(config_key, false);
            ctl(&m, &s, &ro, 48);
            // Guard D (203): the destination is a live layout-5 vault config of the vault program naming the new vault.
            {
                let mut s2 = s.clone();
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, c_cfg), G_GOV_DEST); // DEST NAMES: another vault's config
                ctl(&m, &s2, &gov67(gov_vault, true, &third.to_bytes(), b_cfg), G_GOV_DEST); // DEST NAMES: another vault
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, stranger), G_GOV_DEST); // DEST DEAD: a plain address
                let mut wrong = b_acc.clone();
                wrong.owner = program();
                put(&mut s2, b_cfg, wrong);
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST OWNER
                let mut wrong = b_acc.clone();
                wrong.data.truncate(4096);
                put(&mut s2, b_cfg, wrong);
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST SIZE: layout 4
                let mut wrong = b_acc.clone();
                wrong.data[0] = 2;
                put(&mut s2, b_cfg, wrong);
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST TYPE
                let mut wrong = b_acc.clone();
                wrong.data[1] = 4;
                put(&mut s2, b_cfg, wrong);
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST VERSION
                let mut wrong = b_acc.clone();
                wrong.data[32] ^= 1;
                put(&mut s2, b_cfg, wrong);
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST CONFIG PDA: another id
                let mut wrong = b_acc.clone();
                wrong.data[2] = wrong.data[2].wrapping_sub(1);
                put(&mut s2, b_cfg, wrong);
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST CONFIG PDA: another bump
                let mut wrong = b_acc.clone();
                wrong.data[3] = wrong.data[3].wrapping_sub(1);
                put(&mut s2, b_cfg, wrong);
                ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST VAULT PDA: another bump
                // V7 r5 (reviewer F4): the vault's reserved-zero ranges (check_config5), first and last byte of each.
                for i in [16usize, 23, 1044, 1047, 4736, 5119] {
                    let mut wrong = b_acc.clone();
                    wrong.data[i] = 1;
                    put(&mut s2, b_cfg, wrong);
                    ctl(&m, &s2, &gov67(gov_vault, true, &nb, b_cfg), G_GOV_DEST); // DEST RESERVED byte i
                }
                // Look-alike: the vault program's bytes at a non-PDA address naming a non-PDA "vault".
                let fake = Pubkey::new_from_array([0x79; 32]);
                let mut d = b_acc.data.clone();
                d[64..96].copy_from_slice(stranger.as_ref());
                put(&mut s2, fake, acct(d, vault_pid));
                ctl(&m, &s2, &gov67(gov_vault, true, &stranger.to_bytes(), fake), G_GOV_DEST); // DEST LOOK-ALIKE
            }
            step(&mut s, &gov67(gov_vault, true, &nb, b_cfg), "op67-handover");
            assert_eq!(&cfg_of(&s)[8..40], new_gov.as_ref(), "op67 moves governance");
            // The old vault lost every governance op; the new one has them.
            ctl(&m, &s, &v7_ix(58, gov_vault, true), 51);
            ctl(&m, &s, &gov67(gov_vault, true, &third.to_bytes(), c_cfg), 51);
            let fee = |signer: Pubkey| Instruction::new_with_bytes(program(), &[&[66u8][..], &zero].concat(), vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(signer, true)]);
            ctl(&m, &s, &fee(gov_vault), 51);
            let paused0 = v7_byte(&s);
            v7_step(&m, &mut s, &v7_ix(58, new_gov, true), "op67-new-gov-unpause");
            v7_step(&m, &mut s, &v7_ix(57, new_gov, true), "op67-new-gov-pause");
            assert_eq!((paused0, v7_byte(&s)), (1, 1), "op67: the new vault pauses");
            {
                let ix = fee(new_gov);
                let mut sub = subset(&s, &ix);
                invoke(&m, &mut sub, &ix, "op67-new-gov-fee-dest");
                merge(&mut s, sub);
            }
            // And hands it on the same way.
            step(&mut s, &gov67(new_gov, true, &third.to_bytes(), c_cfg), "op67-hand-on");
            assert_eq!(&cfg_of(&s)[8..40], third.as_ref());
            println!("V7 OP 67 GOVERNANCE HANDOVER PASS: governance-only (151: stranger, unsigned, the new vault itself), self and bad data (152: short, long, 2 or 4 accounts), read-only Config (148), destination names another vault / dead / owner / size / type / version / config PDA (id, bump) / vault PDA bump / look-alike (203), one step moves [8..40] and clears every pending schedule, old vault refused pause/fee/handover after (151), new vault pauses/unpauses/sets fees, hands on to a third vault");
        }
        println!("V7 PAUSE ROWS PASS: governance-only pause/unpause (51/52/48 rows), deposit refused while paused (no expiry, nonzero fails closed), byte diff of every pause op, append/refund/float top-up paused, unpause immediate");
    }

    // ---- 4. Permissionless top-up of Float PDA (op 48) ----
    let topup_ix = |who: Pubkey, amount: u64| -> Instruction {
        let mut d = vec![48];
        d.extend(amount.to_le_bytes());
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(who, true),
                AccountMeta::new(float_key, false),
                AccountMeta::new_readonly(system, false),
            ],
        )
    };
    let mut topup_accs = vec![
        (stranger, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
        (float_key, float_acc.clone()),
        system_acc.clone(),
    ];
    control(&m, &topup_accs, &topup_ix(stranger, 0), 50);
    {
        let mut ix = topup_ix(stranger, 100);
        ix.accounts[0].is_signer = false;
        control(&m, &topup_accs, &ix, 50);
    }
    {
        let mut bad = topup_accs.clone();
        bad[1].1.data[0] = 2;
        control(&m, &bad, &topup_ix(stranger, 100), 47);
    }
    {
        let mut ix = topup_ix(stranger, 100);
        let fake = Pubkey::new_unique();
        ix.accounts[1].pubkey = fake;
        let mut bad = topup_accs.clone();
        bad[1].0 = fake;
        control(&m, &bad, &ix, 47);
    }
    // r16: the float is funded with 0.9 SOL at 6,960 x 1.0, scaled with rent(0) for higher schedules so it still
    // covers the suite's sessions (the Config float_target stays 0.9 SOL for the governance rows).
    let float_fund = float_seed.max(float_seed * crate::rent_formula(0) / 890_880);
    cu.push(invoke(&m, &mut topup_accs, &topup_ix(stranger, float_fund), "topup-float-initial"));
    float_acc = topup_accs[1].1.clone();
    let float_min = m.sysvars.rent.minimum_balance(FLOAT_BYTES);
    assert_eq!(float_acc.lamports, float_min + float_fund);
    // P3a float-topup-free: op 48 is not a note action. Twice: lamports +amount each time, contributions unchanged.
    {
        let mut side = topup_accs.clone();
        let c0 = rd_u64(&side[1].1.data, 17);
        for i in 0..2u64 {
            let before = side[1].1.lamports;
            invoke(&m, &mut side, &topup_ix(stranger, 777), "p3a-float-topup-free");
            assert_eq!(side[1].1.lamports, before + 777, "lifecycle p3a float-topup-free {i}");
            assert_eq!(rd_u64(&side[1].1.data, 17), c0, "lifecycle p3a float-topup-free {i}");
        }
    }

    // Admission reserves the rest of the session, not just the account it creates now.
    // Liquid here pays two session rents plus one reservation. The second create must fail
    // before its session account exists. Reclaiming the first must let the second in.
    {
        let sess_rent = m.sysvars.rent.minimum_balance(SESSION_BYTES);
        let phase1 = m.sysvars.rent.minimum_balance(12_800)
            + m.sysvars.rent.minimum_balance(16_384)
            + m.sysvars.rent.minimum_balance(SETUP_FRAME_BYTES);
        // P1a: no cache, so the promise is phase 1 alone.
        let rest = phase1;
        let liquid = rest + sess_rent + sess_rent;
        let mut held = float_acc.clone();
        held.lamports = float_min + liquid;
        let mk = |who: Pubkey| {
            let stake = Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"query"], &program()).0;
            let session = Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"session"], &program()).0;
            let ix = move |role: u8, target: Pubkey, pre: Pubkey| {
                let mut d = vec![43];
                d.extend(digest);
                d.push(role);
                d.extend(0u16.to_le_bytes());
                let mut accounts = vec![
                    AccountMeta::new(float_key, false),
                    AccountMeta::new(who, true),
                    AccountMeta::new(target, false),
                    AccountMeta::new_readonly(system, false),
                    AccountMeta::new_readonly(pre, false),
                    AccountMeta::new_readonly(config_key, false),
                ];
                declare_session(Instruction::new_with_bytes(program(), &d, accounts), role, &root, 0, &who, FEE_ONLY_DIRECT, pool, notetree_key, &nfhash)
            };
            (stake, session, ix)
        };
        let (stake_a, session_a, ix_a) = mk(Pubkey::new_from_array([0x71; 32]));
        let (stake_b, session_b, ix_b) = mk(Pubkey::new_from_array([0x72; 32]));
        let (stake_c, session_c, ix_c) = mk(Pubkey::new_from_array([0x73; 32]));
        let payer_a = Pubkey::new_from_array([0x71; 32]);
        let payer_b = Pubkey::new_from_array([0x72; 32]);
        let payer_c = Pubkey::new_from_array([0x73; 32]);
        let mut store = vec![
            (payer_a, Account { lamports: 2_000_000_000, ..acct(vec![], Pubkey::default()) }),
            (payer_b, Account { lamports: 2_000_000_000, ..acct(vec![], Pubkey::default()) }),
            (payer_c, Account { lamports: 2_000_000_000, ..acct(vec![], Pubkey::default()) }),
            (float_key, held),
            (config_key, config_acc.clone()),
            (pool, pool_acc.clone()),
            (notetree_key, notetree_acc.clone()),
            (stake_a, Account::default()),
            (session_a, Account::default()),
            (stake_b, Account::default()),
            (session_b, Account::default()),
            (stake_c, Account::default()),
            (session_c, Account::default()),
            system_acc.clone(),
        ];
        let open = |m: &Mollusk, store: &mut Vec<(Pubkey, Account)>, who_stake: Pubkey, who_session: Pubkey, ix_stake: Instruction, ix_session: Instruction, label: &str| {
            let mut sub = subset(store, &ix_stake);
            invoke(m, &mut sub, &ix_stake, &format!("{label}-stake"));
            merge(store, sub);
            let mut sub = subset(store, &ix_session);
            invoke(m, &mut sub, &ix_session, &format!("{label}-session"));
            merge(store, sub);
            let _ = (who_stake, who_session);
        };
        open(&m, &mut store, stake_a, session_a, ix_a(5, stake_a, stake_a), ix_a(3, session_a, stake_a), "reserve-a");
        let float_now = store.iter().find(|(k, _)| *k == float_key).unwrap().1.clone();
        assert_eq!(rd_u64(&float_now.data, 1), rest, "lifecycle float reserve missing");
        assert_eq!(rd_u64(&float_now.data, 9), sess_rent, "lifecycle float outstanding missing");
        // r16: float admission at the selected rent, read from the program. The float holds 5 SOL above its own rent;
        // fresh payers open stake + session until op 43 role 3 refuses with Custom(146).
        {
            let (reserved, outstanding) = (rd_u64(&float_now.data, 1), rd_u64(&float_now.data, 9));
            let per = reserved + outstanding;
            let mut fl = float_acc.clone();
            fl.lamports = float_min + 5_000_000_000;
            let mut fs_ = vec![(float_key, fl), (config_key, config_acc.clone()), (pool, pool_acc.clone()),
                               (notetree_key, notetree_acc.clone()), system_acc.clone()];
            let mut admitted = 0u64;
            for i in 0..=255u8 {
                let mut k = [0x9a; 32];
                k[0] = i;
                let who = Pubkey::new_from_array(k);
                let (st, se, ixf) = mk(who);
                fs_.push((who, Account { lamports: 2_000_000_000, ..acct(vec![], Pubkey::default()) }));
                fs_.push((st, Account::default()));
                fs_.push((se, Account::default()));
                let ix = ixf(5, st, st);
                let mut sub = subset(&fs_, &ix);
                invoke(&m, &mut sub, &ix, "r16-admit-stake");
                merge(&mut fs_, sub);
                let ix = ixf(3, se, st);
                let r = exec(&m, &ix, &subset(&fs_, &ix));
                if r.raw_result.is_err() {
                    assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(146))", "lifecycle r16 float admission");
                    break;
                }
                merge(&mut fs_, r.resulting_accounts.clone());
                admitted += 1;
            }
            assert_eq!(admitted, 5_000_000_000 / per, "lifecycle r16 float admission count");
            println!("FLOAT RESERVATION per in-flight withdrawal: reserved(phase 1)={reserved} + outstanding(session rent)={outstanding} = {per} lamports; a 5 SOL float (above its rent) admits {admitted}; 5 SOL / reserved alone = {}", 5_000_000_000 / reserved);
        }
        for (label, ix_stake, ix_session, session_key) in [
            ("reserve-b", ix_b(5, stake_b, stake_b), ix_b(3, session_b, stake_b), session_b),
            ("reserve-c", ix_c(5, stake_c, stake_c), ix_c(3, session_c, stake_c), session_c),
        ] {
            let mut sub = subset(&store, &ix_stake);
            invoke(&m, &mut sub, &ix_stake, &format!("{label}-stake"));
            merge(&mut store, sub);
            let snap = store.clone();
            let sub = subset(&store, &ix_session);
            let r = m.process_instruction(&ix_session, &sub);
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(146))", "lifecycle float reserve missing ({label})");
            let left = r.get_account(&session_key).cloned().unwrap_or_default();
            assert!(left.data.is_empty() && left.owner == Pubkey::default(), "lifecycle float reserve missing ({label} session committed)");
            assert_eq!(store, snap, "lifecycle float reserve missing ({label} store changed)");
        }
        let mut reclaim_data = vec![45];
        reclaim_data.extend(digest);
        // G19: a partial session is reclaimed with the hash it declared at birth.
        reclaim_data.extend(nfhash);
        let reclaim_keys = [
            pool, payer_a, 
            Pubkey::find_program_address(&[b"r4", payer_a.as_ref(), &digest, b"input"], &program()).0,
            Pubkey::find_program_address(&[b"r4", payer_a.as_ref(), &digest, b"progress"], &program()).0,
            Pubkey::find_program_address(&[b"r4", payer_a.as_ref(), &digest, b"output"], &program()).0,
            session_a,
            Pubkey::find_program_address(&[b"r4", payer_a.as_ref(), &digest, b"cache"], &program()).0,
            stake_a,
            Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &nfhash], &program()).0,
            Pubkey::new_from_array([0x74; 32]),
            system,
            float_key,
            notetree_key,
            config_key,
        ];
        let reclaim = Instruction::new_with_bytes(
            program(),
            &reclaim_data,
            reclaim_keys.iter().enumerate().map(|(i, k)| {
                if i == 10 || i == 13 { AccountMeta::new_readonly(*k, false) } else { AccountMeta::new(*k, false) }
            }).collect(),
        );
        let mut sub = subset(&store, &reclaim);
        invoke(&m, &mut sub, &reclaim, "reserve-reclaim-a");
        merge(&mut store, sub);
        let sub = subset(&store, &ix_b(3, session_b, stake_b));
        let ix = ix_b(3, session_b, stake_b);
        let r = exec(&m, &ix, &sub);
        assert!(r.raw_result.is_ok(), "lifecycle float release missing: {:?}", r.raw_result);
        let _ = sub;
    }

    // G3: one lamport already in the session PDA, plus one donated after create, must still reclaim.
    // The counters return to 0. The extra lamports sit in the float.
    {
        let sess_rent = m.sysvars.rent.minimum_balance(SESSION_BYTES);
        let who = Pubkey::new_from_array([0x75; 32]);
        let stake = Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"query"], &program()).0;
        let session = Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"session"], &program()).0;
        let ix = |role: u8, target: Pubkey, pre: Pubkey| {
            let mut d = vec![43];
            d.extend(digest);
            d.push(role);
            d.extend(0u16.to_le_bytes());
            let metas = vec![
                AccountMeta::new(float_key, false),
                AccountMeta::new(who, true),
                AccountMeta::new(target, false),
                AccountMeta::new_readonly(system, false),
                AccountMeta::new_readonly(pre, false),
                AccountMeta::new_readonly(config_key, false),
            ];
            declare_session(Instruction::new_with_bytes(program(), &d, metas), role, &root, 0, &who, FEE_ONLY_DIRECT, pool, notetree_key, &nfhash)
        };
        let mut store = vec![
            (who, Account { lamports: 2_000_000_000, ..acct(vec![], Pubkey::default()) }),
            (float_key, float_acc.clone()),
            (config_key, config_acc.clone()),
            (pool, pool_acc.clone()),
            (notetree_key, notetree_acc.clone()),
            (stake, Account::default()),
            (session, Account { lamports: 1, ..Account::default() }),
            system_acc.clone(),
        ];
        let ix_stake = ix(5, stake, stake);
        let mut sub = subset(&store, &ix_stake);
        invoke(&m, &mut sub, &ix_stake, "donation-stake");
        merge(&mut store, sub);
        let ix_session = ix(3, session, stake);
        let mut sub = subset(&store, &ix_session);
        invoke(&m, &mut sub, &ix_session, "donation-session");
        merge(&mut store, sub);
        store.iter_mut().find(|(k, _)| *k == session).unwrap().1.lamports += 1;
        let float_before = store.iter().find(|(k, _)| *k == float_key).unwrap().1.lamports;
        let mut reclaim_data = vec![45];
        reclaim_data.extend(digest);
        // G19: a partial session is reclaimed with the hash it declared at birth.
        reclaim_data.extend(nfhash);
        let keys = [
            pool, who,
            Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"input"], &program()).0,
            Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"progress"], &program()).0,
            Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"output"], &program()).0,
            session,
            Pubkey::find_program_address(&[b"r4", who.as_ref(), &digest, b"cache"], &program()).0,
            stake,
            Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &nfhash], &program()).0,
            Pubkey::new_from_array([0x76; 32]),
            system,
            float_key,
            notetree_key,
            config_key,
        ];
        let reclaim = Instruction::new_with_bytes(
            program(),
            &reclaim_data,
            keys.iter().enumerate().map(|(i, k)| {
                if i == 10 || i == 13 { AccountMeta::new_readonly(*k, false) } else { AccountMeta::new(*k, false) }
            }).collect(),
        );
        let mut sub = subset(&store, &reclaim);
        invoke(&m, &mut sub, &reclaim, "donation desync");
        merge(&mut store, sub);
        let float_now = &store.iter().find(|(k, _)| *k == float_key).unwrap().1;
        assert_eq!(rd_u64(&float_now.data, 1), 0, "lifecycle donation desync");
        assert_eq!(rd_u64(&float_now.data, 9), 0, "lifecycle donation desync");
        let stake_rent = m.sysvars.rent.minimum_balance(STAKE_BYTES);
        assert_eq!(float_now.lamports, float_before + sess_rent + 1 + stake_rent, "lifecycle donation desync");
        assert!(store.iter().find(|(k, _)| *k == session).unwrap().1.data.is_empty(), "lifecycle donation desync");
    }

    // ---- 5. Main lifecycle accounts (14 accounts: 0..11 + 12: notetree + 13: config) ----
    let mut accounts = vec![
        (pool, pool_acc.clone()),
        (payer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
    ];
    let sizes = [input.len(), 16384, SETUP_FRAME_BYTES, SESSION_BYTES, 0, STAKE_BYTES];
    for i in 0..6 {
        accounts.push((keys[i], Account::default()));
    }
    accounts.push((nf, Account::default()));
    accounts.push((recipient_key, acct(vec![], Pubkey::default())));
    accounts.push(system_acc.clone());
    accounts.push((float_key, float_acc.clone()));
    accounts.push((notetree_key, notetree_acc.clone()));
    accounts.push((config_key, config_acc.clone()));

    let base = Instruction::new_with_bytes(
        program(),
        &[],
        accounts
            .iter()
            .enumerate()
            .map(|(i, (k, _))| {
                if i == 10 || i == 13 {
                    AccountMeta::new_readonly(*k, false)
                } else {
                    AccountMeta::new(*k, i == 1)
                }
            })
            .collect(),
    );
    let mut lifecycle = base.clone();
    lifecycle.data = vec![39];
    lifecycle.data.extend(digest);
    lifecycle.data.extend(nfhash);

    let create_for = |who: Pubkey, who_keys: &[Pubkey], role: usize, pre: usize| -> Instruction {
        let mut d = vec![43];
        d.extend(digest);
        d.push(role as u8);
        d.extend((if role == 0 { input.len() as u16 } else { 0 }).to_le_bytes());
        let mut ix = Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(float_key, false),
                AccountMeta::new(who, true),
                AccountMeta::new(who_keys[role], false),
                AccountMeta::new_readonly(system, false),
                if matches!(role, 0 | 1 | 2 | 4) {
                    AccountMeta::new(who_keys[pre], false)
                } else {
                    AccountMeta::new_readonly(who_keys[pre], false)
                },
                AccountMeta::new_readonly(config_key, false),
            ],
        );
        let (sign, recip, amount) = if who == payer { (pub_sign, recipient_key, pub_amount) } else { (0, who, FEE_ONLY_DIRECT) };
        declare_session(ix, role as u8, &root, sign, &recip, amount, pool, notetree_key, &nfhash)
    };
    let create = |role: usize, pre: usize| create_for(payer, &keys, role, pre);
    let pre = |role: usize| match role { 5 | 3 => 5, _ => 3 };
    let fresh = accounts.clone();

    // One append after the proof still admits that proof's root. 257 appends reject it in the
    // same transaction as the stake, and the stake is not created.
    {
        let mut side = fresh.clone();
        let (pre_x, cm_x) = pre_and_leaf(0xEE, 10_000_000);
        // merge only updates keys already in the store. The pending PDA has to be here or the append sees an empty account.
        side.push((crate::notes::pending_pda(&cm_x), Account { lamports: 1, ..Account::default() }));
        side.push((crate::notes::seen_pda(&cm_x), Account { lamports: 1, ..Account::default() }));
        let dep = deposit_ix(payer, 10_000_000, &pre_x, &cm_x);
        let mut sub = subset(&side, &dep);
        invoke(&m, &mut sub, &dep, "pin-one-deposit");
        merge(&mut side, sub);
        let app = append_ix(payer, &cm_x);
        let mut sub = subset(&side, &app);
        invoke(&m, &mut sub, &app, "pin-one-append");
        merge(&mut side, sub);
        assert_ne!(&side[0].1.data[4..40], &root[..], "one append must move the pool root");
        assert!(ring_has(&side[12].1.data, &root), "proof root must remain in the ring after one append");
        let session_ix = create(3, 5);
        // P2 birth reads Config: a session born under an 800-slot Config deadline carries 800 in its header.
        {
            let mut s800 = side.clone();
            s800.iter_mut().find(|(k, _)| *k == config_key).expect("config in side").1.data[168..170].copy_from_slice(&800u16.to_le_bytes());
            let r8 = exec_tx(&m, &[create(5, 5), session_ix.clone()], &s800);
            assert!(r8.raw_result.is_ok(), "p2 birth 800: {:?}", r8.raw_result);
            let b8 = r8.resulting_accounts.iter().find(|(k, _)| *k == keys[3]).expect("born 800").1.clone();
            assert_eq!(rd_u16(&b8.data, 129), 800, "lifecycle p2 birth reads config");
            // A Config deadline outside the bounds is refused at birth.
            for bad in [749u16, 9_001] {
                let mut sb = side.clone();
                sb.iter_mut().find(|(k, _)| *k == config_key).unwrap().1.data[168..170].copy_from_slice(&bad.to_le_bytes());
                let rb = exec_tx(&m, &[create(5, 5), session_ix.clone()], &sb);
                assert_eq!(format!("{:?}", rb.raw_result), "Err(InstructionError(1, Custom(188)))", "lifecycle guard 88 missing");
            }
        }
        let r = exec_tx(&m, &[create(5, 5), session_ix.clone()], &side);
        assert!(r.raw_result.is_ok(), "one later append rejected the proof root: {:?}", r.raw_result);
        {
            assert_eq!(session_ix.accounts[7].pubkey, side[12].0, "account 7 is the tree");
            // Same bytes, other address, other owner.
            let fake = Pubkey::new_unique();
            let mut sp = side.clone();
            let mut t = sp[12].1.clone();
            t.owner = Pubkey::new_unique();
            sp.push((fake, t));
            let mut ix = session_ix.clone();
            ix.accounts[7].pubkey = fake;
            let rf = exec_tx(&m, &[create(5, 5), ix], &sp);
            assert_eq!(format!("{:?}", rf.raw_result), "Err(InstructionError(1, Custom(161)))", "fake tree at op 43");
            // Same bytes (tree id 0), owned by the pool program, at another address: what a role-0 account can be made to hold.
            let fake2 = Pubkey::new_unique();
            let mut sp2 = side.clone();
            let t2 = sp2[12].1.clone();
            sp2.push((fake2, t2));
            let mut ix2 = session_ix.clone();
            ix2.accounts[7].pubkey = fake2;
            let rf2 = exec_tx(&m, &[create(5, 5), ix2], &sp2);
            assert_eq!(format!("{:?}", rf2.raw_result), "Err(InstructionError(1, Custom(161)))", "look-alike of tree 0 at op 43");
        }
        let born = r.resulting_accounts.iter().find(|(k, _)| *k == keys[3]).expect("born session").1.clone();
        assert_eq!(&born.data[8..44], &root[..], "birth must store the proof root, not the pool's current root");
        assert_eq!(born.data[44], 1);
        assert_eq!(u16::from_le_bytes(born.data[94..96].try_into().unwrap()), 1, "pin-one birth count");
        assert_eq!(&born.data[96..128], &nfhash[..], "lifecycle g17 birth nullifier");
        assert_eq!(born.data[128], 0, "lifecycle g17 birth late");
        assert_eq!(rd_u16(&born.data, 129), 9_000, "lifecycle p2 birth deadline header");
        // G12: birth counts signatures. The same transaction with a second signer counts 2.
        {
            let mut two = session_ix.clone();
            two.accounts[5].is_signer = true;
            let r2 = exec_tx(&m, &[create(5, 5), two], &side);
            assert!(r2.raw_result.is_ok(), "lifecycle g12 birth signatures: {:?}", r2.raw_result);
            let b2 = r2.resulting_accounts.iter().find(|(k, _)| *k == keys[3]).expect("g12 born session").1.clone();
            assert_eq!(u16::from_le_bytes(b2.data[94..96].try_into().unwrap()), 2, "lifecycle g12 birth signatures");
        }
        {
            let rr = exec_tx(&m, &[session_ix.clone(), session_ix.clone()], &r.resulting_accounts);
            assert!(rr.raw_result.is_ok(), "two-ix dedup: {:?}", rr.raw_result);
            let sess = rr.resulting_accounts.iter().find(|(k, _)| *k == keys[3]).expect("dedup session");
            let txc = u16::from_le_bytes(sess.1.data[TX_COUNT_OFF..TX_COUNT_OFF + 2].try_into().unwrap());
            assert_eq!(txc, 2, "two-ix dedup tail");
        }
        let mut grown = r.resulting_accounts;
        for step in 1..sizes[3].div_ceil(10240) {
            let mut sub = subset(&grown, &session_ix);
            invoke(&m, &mut sub, &session_ix, &format!("pin-one-grow-{step}"));
            merge(&mut grown, sub);
        }
        let sess = grown.iter().find(|(k, _)| *k == keys[3]).expect("full session");
        assert_eq!(&sess.1.data[META_OFF + 4..META_OFF + 40], &root[..], "stamp must pin the proof root");
        assert_eq!(sess.1.data[META_OFF + 150], 1);
        assert_ne!(&grown.iter().find(|(k, _)| *k == pool).unwrap().1.data[4..40], &root[..]);
    }
    {
        let mut side = fresh.clone();
        advance_ring(&mut side[12].1.data, 257, 0xA7);
        assert!(!ring_has(&side[12].1.data, &root), "257 appends must drop the proof root");
        let payer_before = side[1].1.lamports;
        let stake_before = side.iter().find(|(k, _)| *k == keys[5]).unwrap().1.clone();
        let r = exec_tx(&m, &[create(5, 5), create(3, 5)], &side);
        assert!(
            format!("{:?}", r.raw_result).contains("Custom(164)"),
            "lifecycle ring check missing: {:?}",
            r.raw_result
        );
        let payer_after = r.resulting_accounts.iter().find(|(k, _)| *k == payer).unwrap();
        let stake_after = r.resulting_accounts.iter().find(|(k, _)| *k == keys[5]).unwrap();
        assert_eq!(payer_after.1.lamports, payer_before, "lifecycle ring check missing");
        assert_eq!(stake_after.1.lamports, stake_before.lamports, "lifecycle ring check missing");
        assert_eq!(stake_after.1.data, stake_before.data, "lifecycle ring check missing");
    }
    // V7 rollover test 3: tree 0 sealed and tree 1 active with 300 appends (more than the 256-root ring). The note's
    // root is still in tree 0's frozen ring, so birth against tree 0 succeeds; against tree 1 the root is unknown.
    {
        let mut side = fresh.clone();
        assert_eq!(side[12].0, notetree_key);
        assert!(ring_has(&side[12].1.data, &root), "v7 test 3 setup: root in tree 0");
        let ring0 = side[12].1.data.clone();
        side[12].1.data[25] = 1;
        side[12].1.data[27] = 1;
        let (t1, b1) = Pubkey::find_program_address(&[b"notetree-r4", &1u32.to_le_bytes()], &program());
        let mut t1d = vec![0u8; NOTETREE_BYTES];
        t1d[0] = 1;
        t1d[1] = 20;
        t1d[2..4].copy_from_slice(&(ROOT_RING_LEN as u16).to_le_bytes());
        wr_u32(&mut t1d, 12, 1);
        wr_u32(&mut t1d, 20, 1);
        t1d[26] = b1;
        t1d[RING_OFF..RING_OFF + 36].copy_from_slice(&pool_stmt::notetree::empty_root_bytes());
        advance_ring(&mut t1d, 300, 0xB3);
        assert!(!ring_has(&t1d, &root));
        let t1acc = Account { lamports: m.sysvars.rent.minimum_balance(NOTETREE_BYTES), data: t1d, owner: program(), executable: false, rent_epoch: u64::MAX };
        side.push((t1, t1acc));
        wr_u32(&mut side[0].1.data, 100, 1);
        let r = exec_tx(&m, &[create(5, 5), create(3, 5)], &side);
        assert!(r.raw_result.is_ok(), "v7 test 3: birth against the sealed tree 0: {:?}", r.raw_result);
        let born = r.resulting_accounts.iter().find(|(k, _)| *k == keys[3]).expect("v7 test 3 session").1.clone();
        assert_eq!(&born.data[8..44], &root[..], "v7 test 3 pinned root");
        assert_eq!(&r.resulting_accounts.iter().find(|(k, _)| *k == notetree_key).unwrap().1.data[64..], &ring0[64..], "v7 test 3 birth leaves tree 0 as it was");
        let mut on1 = create(3, 5);
        assert_eq!(on1.accounts[7].pubkey, notetree_key);
        on1.accounts[7].pubkey = t1;
        let r1 = exec_tx(&m, &[create(5, 5), on1], &side);
        assert_eq!(format!("{:?}", r1.raw_result), "Err(InstructionError(1, Custom(164)))", "v7 test 3: tree 1 does not hold tree 0's root");
        println!("V7 ROLLOVER TEST 3 PASS: birth on a sealed tree's frozen ring after 300 appends to tree 1");
    }
    {
        let mut side = fresh.clone();
        let stake_ix = create(5, 5);
        let mut sub = subset(&side, &stake_ix);
        invoke(&m, &mut sub, &stake_ix, "exit-cost-stake");
        merge(&mut side, sub);
        let rent33 = m.sysvars.rent.minimum_balance(33);
        let too_small = rent33 + 5_000 * CAP_CAPPED_T192 + 100_000 - 1;
        let mut ix = create(3, 5);
        assert_eq!(ix.data.len(), 145);
        ix.data[105..113].copy_from_slice(&too_small.to_le_bytes());
        control(&m, &subset(&side, &ix), &ix, 78);
        assert!(side.iter().find(|(k, _)| *k == keys[3]).unwrap().1.data.is_empty(), "lifecycle guard 78 missing");
        // r3 A2: covering K and the fee is not enough. The recipient must also be left the rent of an empty account,
        // so the payout cannot fail on rent however little the recipient holds by then (guard 95).
        let rent0 = m.sysvars.rent.minimum_balance(0);
        for amount in [too_small + 1, too_small + rent0] {
            ix.data[105..113].copy_from_slice(&amount.to_le_bytes());
            control(&m, &subset(&side, &ix), &ix, 95);
        }
        assert!(side.iter().find(|(k, _)| *k == keys[3]).unwrap().1.data.is_empty(), "lifecycle guard 95 missing");
        // P1b birth cap exact: a relayed birth needs rent + 5,000 * the capped cap (96) + the contribution + rent0, no more.
        ix.data[105..113].copy_from_slice(&(too_small + 1 + rent0).to_le_bytes());
        let r = exec(&m, &ix, &subset(&side, &ix));
        assert!(r.raw_result.is_ok(), "lifecycle a2 birth floor exact: {:?}", r.raw_result);
        println!("A2 birth floor: relayed exit min={} (kmax+fee={} + rent0={rent0})", too_small + 1 + rent0, too_small + 1);
    }
    // P3a birth rows (DESIGN 3.3 birth_ok, 3.5). Each refused case leaves the payer and session untouched.
    {
        let mut side = fresh.clone();
        let stake_ix = create(5, 5);
        let mut sub = subset(&side, &stake_ix);
        invoke(&m, &mut sub, &stake_ix, "p3a-birth-stake");
        merge(&mut side, sub);
        let base = create(3, 5);
        let with = |sign: u8, recip: &Pubkey, amount: u64| {
            let mut ix = base.clone();
            ix.data[72] = sign;
            ix.data[73..105].copy_from_slice(recip.as_ref());
            ix.data[105..113].copy_from_slice(&amount.to_le_bytes());
            ix
        };
        let other = Pubkey::new_from_array([0x5c; 32]);
        let at_fee = |fee: u64| {
            let mut s = side.clone();
            wr_u64(&mut s.iter_mut().find(|(k, _)| *k == config_key).unwrap().1.data, 104, fee);
            s
        };
        let refused = |s: &[(Pubkey, Account)], ix: &Instruction, id: u32, row: &str| {
            let r = exec(&m, ix, &subset(s, ix));
            assert_eq!(format!("{:?}", r.raw_result), format!("Err(Custom({}))", 100 + id), "lifecycle p3a {row}");
            let p = r.resulting_accounts.iter().find(|(k, _)| *k == payer).unwrap();
            assert_eq!(p.1.lamports, s.iter().find(|(k, _)| *k == payer).unwrap().1.lamports, "lifecycle p3a {row} rent");
        };
        // The mode byte is stamped when the session reaches full size; the P3b mode rows are in the live hooks.
        let accepted = |s: &[(Pubkey, Account)], ix: &Instruction, row: &str| {
            let r = exec(&m, ix, &subset(s, ix));
            assert!(r.raw_result.is_ok(), "lifecycle p3a {row}: {:?}", r.raw_result);
        };
        // topup-recipient-birth (L7): a top-up naming someone else is refused at op 43, before any rent.
        refused(&side, &with(1, &other, 200_000_000), 59, "topup-recipient-birth");
        refused(&side, &with(1, &float_key, 200_000_000), 59, "topup-recipient-birth");
        // topup-zero: p = 0 pays the fee and is accepted; at fee 0 it moves nothing and is refused.
        accepted(&side, &with(1, &payer, 0), "topup-zero");
        refused(&at_fee(0), &with(1, &payer, 0), 92, "topup-zero");
        accepted(&at_fee(0), &with(1, &payer, 1), "topup-zero");
        // fee-zero-spend: sign 0, amount 0 is refused for every recipient (the zero exemption is gone).
        refused(&side, &with(0, &other, 0), 92, "fee-zero-spend");
        refused(&side, &with(0, &payer, 0), 92, "fee-zero-spend");
        refused(&side, &with(0, &float_key, 0), 92, "fee-zero-spend");
        // fee-zero-feeonly: at fee 0 a fee-only amount 0 is still refused (PJ-4).
        refused(&at_fee(0), &with(0, &float_key, 0), 92, "fee-zero-feeonly");
        // fee-only-range (P3b): fee <= amount <= fee + kmax (capped T192).
        let kmax = m.sysvars.rent.minimum_balance(33) + 5_000 * CAP_CAPPED_T192;
        // r16: 1,600,560 at 6,960 x 1.0; follows the POOL_RENT schedule.
        assert_eq!(kmax, crate::rent_formula(33) + 5_000 * CAP_CAPPED_T192);
        accepted(&side, &with(0, &float_key, 100_000), "fee-only-range");
        accepted(&side, &with(0, &float_key, 100_001), "fee-only-range");
        accepted(&side, &with(0, &float_key, 100_000 + kmax), "fee-only-range");
        refused(&side, &with(0, &float_key, 100_000 + kmax + 1), 91, "fee-only-range");
        refused(&side, &with(0, &float_key, 99_999), 91, "fee-only-range");
        accepted(&at_fee(7), &with(0, &float_key, 7), "fee-only-range");
        // PJ-4 at fee 0: a relayed fee-only spend covering K still works; zero is refused above.
        accepted(&at_fee(0), &with(0, &float_key, kmax), "fee-only-range");
        refused(&at_fee(0), &with(0, &float_key, kmax + 1), 91, "fee-only-range");
        // A direct exit below the fee is still G74; at the fee it is accepted.
        refused(&side, &with(0, &payer, 99_999), 74, "exit-regression");
        accepted(&side, &with(0, &payer, 100_000), "exit-regression");
        // V7 B2: a paused pool refuses a top-up birth (96); open again once unpaused. Exit births of every kind (direct,
        // relayed, fee-only) are born while paused.
        let topup = with(1, &payer, 200_000_000);
        accepted(&side, &topup, "v7 topup-birth open");
        refused(&v7_paused(&side, 1), &topup, G_PAUSED, "v7 topup-birth paused");
        refused(&v7_paused(&side, 2), &topup, G_PAUSED, "v7 topup-birth nonzero byte");
        accepted(&v7_paused(&side, 0), &topup, "v7 topup-birth unpaused");
        let paused = v7_paused(&side, 1);
        accepted(&paused, &with(0, &payer, 100_000), "v7 direct-exit birth paused");
        accepted(&paused, &with(0, &float_key, 100_000), "v7 fee-only birth paused");
        accepted(&paused, &with(0, &float_key, 100_000 + kmax), "v7 relayed fee-only birth paused");
        accepted(&paused, &with(0, &other, 200_000_000), "v7 relayed-exit birth paused");
        // The stake and the refused birth share one transaction: nothing of it lands.
        {
            let st = v7_paused(&fresh, 1);
            let r = exec_tx(&m, &[create(5, 5), topup.clone()], &st);
            assert_eq!(format!("{:?}", r.raw_result), format!("Err(InstructionError(1, Custom({})))", 100 + G_PAUSED), "lifecycle guard {G_PAUSED} missing");
            assert_eq!(r.resulting_accounts.iter().find(|(k, _)| *k == payer).unwrap().1.lamports, st.iter().find(|(k, _)| *k == payer).unwrap().1.lamports, "v7 paused top-up tx rolled back");
        }
        println!("V7 PAUSE BIRTH ROWS PASS: top-up birth refused while paused, open when unpaused; direct, relayed and fee-only births pass while paused");
    }

    // Guards 26..=36, 46, 47
    for id in [26u32, 27, 28, 29, 30, 31, 36, 46, 47] {
        let mut bad = fresh.clone();
        if id >= 30 && id != 36 && id != 47 {
            for r in [5, 3] {
                let ix = create(r, pre(r));
                for step in 0..sizes[r].div_ceil(10240) {
                    let mut sub = subset(&bad, &ix);
                    invoke(&m, &mut sub, &ix, &format!("guard-{id}-prereq-{r}-{step}"));
                    merge(&mut bad, sub);
                }
            }
        }
        let mut ix = create(1, 3);
        match id {
            26 => { ix.data.pop(); }
            27 => ix.data[33] = 6,
            28 => { ix = create(0, 3); ix.data[34..36].copy_from_slice(&12801u16.to_le_bytes()); }
            29 => { ix.accounts[2].pubkey = keys[4]; }
            30 => {
                ix = create(0, 3);
                ix.data[34..36].copy_from_slice(&((input.len() - 1) as u16).to_le_bytes());
                let k = ix.accounts[2].pubkey;
                let i = bad.iter().position(|(x, _)| *x == k).unwrap();
                bad[i].1 = Account { lamports: 1_000_000_000, data: vec![0; input.len()], owner: program(), executable: false, rent_epoch: u64::MAX };
            }
            31 => { bad[3].1.data = vec![1]; }
            36 => {}
            46 => { bad[11].1.lamports = float_min + m.sysvars.rent.minimum_balance(16384) - 1; }
            47 => { bad[11].1.owner = Pubkey::new_unique(); }
            _ => unreachable!(),
        }
        control(&m, &subset(&bad, &ix), &ix, id);
    }
    {
        let mut ix = create(1, 3);
        let fake = Pubkey::new_unique();
        ix.accounts[4].pubkey = fake;
        let mut bad = fresh.clone();
        bad.push((fake, Account { lamports: 1_000_000_000, data: vec![0; SESSION_BYTES], owner: program(), executable: false, rent_epoch: u64::MAX }));
        control(&m, &subset(&bad, &ix), &ix, 36);
    }

    // Phase 1 create (5, 3, 0, 1, 2)
    accounts[7].1.lamports = 1;
    let payer_start = accounts[1].1.lamports;
    let float_start = accounts[11].1.lamports;
    let pool_start = accounts[0].1.lamports;
    for r in [5, 3, 0, 1, 2] {
        let ix = create(r, pre(r));
        for step in 0..sizes[r].div_ceil(10240) {
            let mut sub = subset(&accounts, &ix);
            cu.push(invoke(&m, &mut sub, &ix, &format!("create-{r}-{step}")));
            merge(&mut accounts, sub);
            if r == 3 && step == 0 {
                // P2 deadline-birth-snapshot: Config changes after birth; stamp must keep birth's value.
                accounts[13].1.data[168..170].copy_from_slice(&800u16.to_le_bytes());
                let mut half = accounts.clone();
                let mut rix = base.clone();
                rix.data = lifecycle.data.clone();
                rix.data[0] = 45;
                rix.accounts[1].is_signer = false;
                // G19: a partial session declared its hash in the header. Any other hash is refused.
                let mut wrong = rix.clone();
                wrong.data[33] ^= 1;
                let key = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &wrong.data[33..65]], &program()).0;
                wrong.accounts[8].pubkey = key;
                let mut w = half.clone();
                w.push((key, Account::default()));
                control(&m, &w, &wrong, 86);
                let f0 = half[11].1.lamports;
                let held = half[5].1.lamports + half[7].1.lamports;
                invoke(&m, &mut half, &rix, "reclaim-partial");
                assert_eq!(half[11].1.lamports, f0 + held);
            }
        }
        unchanged(&m, &subset(&accounts, &ix), &ix, "create");
    }
    {
        let mut ix = create(3, 5);
        ix.data[73] ^= 1;
        control(&m, &subset(&accounts, &ix), &ix, 80);
    }
    // G17: birth reads the declared nullifier's tombstone. Any other account in that slot is refused, so a
    // session born after the payout cannot hide the tombstone and be born "not late".
    {
        let mut side = fresh.clone();
        let stake_ix = create(5, 5);
        let mut sub = subset(&side, &stake_ix);
        invoke(&m, &mut sub, &stake_ix, "g17-birth-pin-stake");
        merge(&mut side, sub);
        let mut ix = create(3, 5);
        assert_eq!(ix.accounts[8].pubkey, nf, "g17 birth nullifier slot");
        ix.accounts[8].pubkey = Pubkey::new_unique();
        control(&m, &subset(&side, &ix), &ix, 85);
    }
    // P1a dead-role-4 (before attach): role 4 is refused before any funding.
    {
        let ix = create(4, pre(4));
        control(&m, &subset(&accounts, &ix), &ix, 27);
    }
    assert_eq!(&accounts[5].1.data[META_OFF + 40..META_OFF + 72], &nfhash[..], "lifecycle g17 stamp nullifier");
    assert_eq!(accounts[5].1.data[LATE_ATTACH_OFF], 0, "lifecycle g17 stamp late");
    assert_eq!(rd_u16(&accounts[5].1.data, DEADLINE_TAIL_OFF), 9_000, "lifecycle p2 deadline-birth-snapshot");
    assert_eq!(accounts[5].1.data[LAYOUT_OFF], 2, "lifecycle p2 stamp layout");
    // P1b relayed-born-capped: this exit pays a recipient other than the payer, so stamp writes mode 2.
    assert_eq!(accounts[5].1.data[MODE_OFF], 2, "lifecycle p1b relayed-born-capped");
    accounts[13].1.data[168..170].copy_from_slice(&9_000u16.to_le_bytes());
    let stake = accounts[7].1.lamports;
    let phase1_fronted: u64 = [0, 1, 2, 3].iter().map(|&i| m.sysvars.rent.minimum_balance(sizes[i])).sum();
    // P1a: phase 2 holds the session only.
    let phase2_fronted: u64 = m.sysvars.rent.minimum_balance(sizes[3]);
    let peak_fronted = phase1_fronted.max(phase2_fronted);
    assert!(peak_fronted <= float_fund);
    assert_eq!(payer_start - accounts[1].1.lamports, stake - 1);
    assert_eq!(float_start - accounts[11].1.lamports, phase1_fronted);
    assert_eq!(accounts[0].1.lamports, pool_start);

    // Concurrent B with short float -> Custom(146), then top-up enables B
    {
        let mut conc = vec![
            (float_key, accounts[11].1.clone()),
            (payer_b, acct(vec![], Pubkey::default())),
            (stranger, acct(vec![], Pubkey::default())),
            (config_key, config_acc.clone()),
            system_acc.clone(),
        ];
        for i in 0..6 {
            conc.push((keys_b[i], Account::default()));
        }
        conc.push((pool, accounts[0].1.clone()));
        conc.push((notetree_key, accounts[12].1.clone()));
        // P1a: a no-cache session needs its rent plus the phase-1 promise. Leave the float one lamport short of that.
        let b_need = m.sysvars.rent.minimum_balance(SESSION_BYTES)
            + m.sysvars.rent.minimum_balance(12_800)
            + m.sysvars.rent.minimum_balance(16_384)
            + m.sysvars.rent.minimum_balance(SETUP_FRAME_BYTES);
        conc[0].1.lamports = float_min + rd_u64(&conc[0].1.data, 1) + b_need - 1;
        let ix_b5 = create_for(payer_b, &keys_b, 5, 5);
        let mut sub = subset(&conc, &ix_b5);
        invoke(&m, &mut sub, &ix_b5, "concurrent-b-stake");
        merge(&mut conc, sub);
        let ix_b3 = create_for(payer_b, &keys_b, 3, 5);
        control(&m, &subset(&conc, &ix_b3), &ix_b3, 46);
        {
            let mut half_float = conc.clone();
            half_float[0].1.lamports = float_min + m.sysvars.rent.minimum_balance(sizes[3]) + 100_000_000;
            control(&m, &subset(&half_float, &ix_b3), &ix_b3, 46);
        }
        let ix_top = topup_ix(stranger, peak_fronted);
        let mut sub = subset(&conc, &ix_top);
        invoke(&m, &mut sub, &ix_top, "concurrent-topup-enables-b");
        merge(&mut conc, sub);
        for r in [3, 0, 1, 2] {
            let ix = create_for(payer_b, &keys_b, r, pre(r));
            for step in 0..sizes[r].div_ceil(10240) {
                let mut sub = subset(&conc, &ix);
                invoke(&m, &mut sub, &ix, &format!("concurrent-b-create-{r}-{step}"));
                merge(&mut conc, sub);
            }
        }
    }

    // Upload + setup-0..7 + pre-attach guards
    let upload = |role: usize, offset: usize, bytes: &[u8]| -> Instruction {
        let mut d = vec![46];
        d.extend(digest);
        d.push(role as u8);
        d.extend((offset as u32).to_le_bytes());
        d.extend(bytes);
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![AccountMeta::new(payer, true), AccountMeta::new(keys[role], false), AccountMeta::new_readonly(keys[1], false), AccountMeta::new(keys[3], false)],
        )
    };
    let attacker = Pubkey::new_unique();
    // P-02 (r1): the SDK's v1 input chunk (the largest op 46 that fits a 4,096-byte v1 packet), so this row measures it.
    for (i, chunk) in input.chunks(3743).enumerate() {
        let ix = upload(0, i * 3743, chunk);
        let mut sub = subset(&accounts, &ix);
        cu.push(invoke(&m, &mut sub, &ix, &format!("upload-input-{i}")));
        merge(&mut accounts, sub);
        unchanged(&m, &subset(&accounts, &ix), &ix, "upload resend");
    }
    for id in 37..=43 {
        if id == 42 { continue; }
        let mut ix = upload(0, 0, &input[..32]);
        match id {
            37 => { ix.data.truncate(38); }
            38 => { ix.data[33] = 1; }
            39 => { ix.accounts[1].pubkey = keys[1]; }
            40 => { ix.accounts[2].pubkey = keys[4]; }
            41 => { ix.data[34..38].copy_from_slice(&((input.len() - 31) as u32).to_le_bytes()); }
            43 => { ix.data[38] ^= 1; }
            _ => unreachable!(),
        }
        control(&m, &subset(&accounts, &ix), &ix, id);
    }
    {
        let mut ix = upload(0, 0, &input[..32]);
        ix.accounts[0].is_signer = false;
        control(&m, &subset(&accounts, &ix), &ix, 2);
    }
    let setup_ix = |stage: u8, signer: Pubkey, signs: bool| -> Instruction {
        let mut d = vec![30 + stage];
        d.extend(digest);
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new_readonly(keys[0], false),
                AccountMeta::new(keys[1], false),
                AccountMeta::new(keys[2], false),
                AccountMeta::new_readonly(signer, signs),
                AccountMeta::new(keys[3], false),
            ],
        )
    };
    control(&m, &subset(&accounts, &setup_ix(0, attacker, true)), &setup_ix(0, attacker, true), 44);
    control(&m, &subset(&accounts, &setup_ix(0, payer, false)), &setup_ix(0, payer, false), 45);
    for stage in 0..8 {
        let ix = setup_ix(stage, payer, true);
        cu.push(invoke(&m, &mut accounts, &ix, &format!("setup-{stage}")));
        unchanged(&m, &subset(&accounts, &ix), &ix, "setup");
        if stage == 0 {
            let mut ix = upload(0, 0, &input[..32]);
            ix.data[38] ^= 1;
            control(&m, &subset(&accounts, &ix), &ix, 42);
        }
    }
    for id in [10u32, 11, 12, 14, 17, 18, 20] {
        let mut bad = accounts.clone();
        let mut ix = lifecycle.clone();
        match id {
            10 => bad[2].1.data[0] ^= 1,
            11 => {
                let mut p: pool_stmt::setup::Progress = pool_stmt::binwire::decode_progress(pool_stmt::wire::decode(&bad[3].1.data, 16384).unwrap()).unwrap();
                p.phase = 7;
                bad[3].1.data = pool_stmt::wire::encode(&pool_stmt::binwire::encode_progress(&p), 16384).unwrap();
            }
            12 => bad[4].1.data[4] ^= 1,
            14 => { bad[5].1.data[RECEIPTS_BYTES] ^= 1; }
            17 | 20 => {
                let mut st: pool_stmt::setup::Input = pool_stmt::binwire::decode_input(&bad[2].1.data).unwrap();
                if id == 17 { st.public.pop(); } else { st.public[34] = pool_stmt::t128s10::Val::default(); }
                bad[2].1.data = pool_stmt::binwire::encode_input(&st).unwrap();
                rebind(&mut bad, &mut ix);
            }
            18 => {
                ix.data[33] ^= 1;
                let key = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &ix.data[33..65]], &program()).0;
                bad[8].0 = key;
                ix.accounts[8].pubkey = key;
            }
            _ => unreachable!(),
        }
        control(&m, &bad, &ix, id);
    }
    // Guard 58 (G_BAD_PUB_AMOUNT)
    {
        use p3_field::PrimeCharacteristicRing;
        let mut bad = accounts.clone();
        let mut ix = lifecycle.clone();
        let mut st: pool_stmt::setup::Input = pool_stmt::binwire::decode_input(&bad[2].1.data).unwrap();
        st.public[44] = pool_stmt::t128s10::Val::from_u32(65536);
        bad[2].1.data = pool_stmt::binwire::encode_input(&st).unwrap();
        rebind(&mut bad, &mut ix);
        control(&m, &bad, &ix, 58);
    }
    {
        use p3_field::PrimeCharacteristicRing;
        let mut bad = accounts.clone();
        let mut ix = lifecycle.clone();
        let mut st: pool_stmt::setup::Input = pool_stmt::binwire::decode_input(&bad[2].1.data).unwrap();
        st.public[48] = pool_stmt::t128s10::Val::from_u32(2);
        bad[2].1.data = pool_stmt::binwire::encode_input(&st).unwrap();
        rebind(&mut bad, &mut ix);
        control(&m, &bad, &ix, 58);
    }
    {
        let mut bad = accounts.clone();
        bad[0].1.data[40..48].copy_from_slice(&499_999_999u64.to_le_bytes());
        control(&m, &bad, &lifecycle, 58);
    }

    // G1 and G19: an unattached session has no bound nullifier, but it declared one at birth. Op 45 with any other
    // hash is refused (Custom 186), signed or not, before or after the deadline, so a wrong hash cannot pick the tombstone.
    // G1 and G18: with the declared hash, a tombstone naming another session does not skip the deadline either. An
    // unattached session lost no race. The payer's signature, or the deadline, reclaims it, and the stake goes to the float.
    {
        assert_eq!(accounts[5].1.data.len(), SESSION_BYTES);
        assert_eq!(accounts[5].1.data[META_OFF], 0, "session must still be unattached");
        let attack_nf = [0xABu8; 32];
        let attack_key = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &attack_nf], &program()).0;
        let rent33 = m.sysvars.rent.minimum_balance(33);
        let foreign = move |key: Pubkey| {
            let mut nf_data = vec![2u8; 33];
            nf_data[1..33].copy_from_slice(&[0xEEu8; 32]);
            (key, Account { lamports: rent33, data: nf_data, owner: program(), executable: false, rent_epoch: u64::MAX })
        };
        let mut wrong = lifecycle.clone();
        wrong.data[0] = 45;
        wrong.data[33..65].copy_from_slice(&attack_nf);
        wrong.accounts[1].is_signer = false;
        wrong.accounts[8].pubkey = attack_key;
        let mut wbad = accounts.clone();
        wbad[8] = foreign(attack_key);
        for (signer, slot) in [(false, 100u64), (true, 100), (false, 100 + 9_001)] {
            m.sysvars.clock.slot = slot;
            let mut w = wrong.clone();
            w.accounts[1].is_signer = signer;
            let r = exec(&m, &w, &wbad);
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(186))", "lifecycle g19 wrong hash refused signer={signer} slot={slot}");
        }
        m.sysvars.clock.slot = 100;
        let mut ix = lifecycle.clone();
        ix.data[0] = 45;
        ix.accounts[1].is_signer = false;
        let mut bad = accounts.clone();
        let declared_key = bad[8].0;
        assert_eq!(declared_key, ix.accounts[8].pubkey, "g18 declared nullifier slot");
        bad[8] = foreign(declared_key);
        let mut signed = ix.clone();
        signed.accounts[1].is_signer = true;
        let mut payer_copy = bad.clone();
        let payer_before = payer_copy[1].1.lamports;
        invoke(&m, &mut payer_copy, &signed, "reclaim-unattached-payer");
        assert!(payer_copy[5].1.data.is_empty(), "payer early reclaim left the session");
        assert_eq!(payer_copy[1].1.lamports, payer_before, "lifecycle g18 payer reclaim stake");
        let sess_before = bad[5].1.data.clone();
        let sess_lam = bad[5].1.lamports;
        control(&m, &bad, &ix, 81);
        assert_eq!(bad[5].1.data, sess_before, "lifecycle guard 81 missing");
        assert_eq!(bad[5].1.lamports, sess_lam, "lifecycle guard 81 missing");
        m.sysvars.clock.slot = 100 + 9_001;
        let mut late = bad.clone();
        invoke(&m, &mut late, &ix, "reclaim-unattached-deadline");
        assert!(late[5].1.data.is_empty(), "deadline reclaim left the session");
        assert_eq!(late[1].1.lamports, payer_before, "lifecycle g18 deadline reclaim stake");
        m.sysvars.clock.slot = 100;
    }

    // G8: a System transfer into a cache PDA the session never created. The payer's reclaim
    // still runs, takes nothing from that account, and the float counters return to 0.
    {
        let mut don = accounts.clone();
        assert!(don[6].1.data.is_empty() && don[6].1.owner == Pubkey::default(), "g8 cache already exists");
        let gift = m.sysvars.rent.minimum_balance(0);
        don[6].1.lamports = gift;
        let mut ix = lifecycle.clone();
        ix.data[0] = 45;
        invoke(&m, &mut don, &ix, "g8 donated cache reclaim");
        assert!(don[5].1.data.is_empty(), "lifecycle g8 reclaim left the session");
        assert_eq!(don[6].1.lamports, gift, "lifecycle g8 reclaim took the donation");
        assert_eq!(rd_u64(&don[11].1.data, 1), 0, "lifecycle g8 reclaim counters");
        assert_eq!(rd_u64(&don[11].1.data, 9), 0, "lifecycle g8 reclaim counters");
    }

    // G9: the same payer re-creates a session on an input digest that already paid. The paid
    // tombstone names this session address, but this session never bound it. An early reclaim
    // forfeits the stake to the float, and the tombstone stays.
    {
        let mut reuse = accounts.clone();
        let session_key = reuse[5].0;
        reuse[8].1 = Account {
            lamports: m.sysvars.rent.minimum_balance(33),
            data: { let mut d = vec![2u8; 33]; d[1..33].copy_from_slice(session_key.as_ref()); d },
            owner: program(),
            executable: false,
            rent_epoch: u64::MAX,
        };
        let tomb = reuse[8].1.clone();
        let stake_lam = reuse[7].1.lamports;
        assert!(stake_lam > 0, "g9 stake missing");
        let payer_before = reuse[1].1.lamports;
        let float_before = reuse[11].1.lamports;
        let held: u64 = reuse[2..8].iter().map(|(_, a)| a.lamports).sum();
        let mut ix = lifecycle.clone();
        ix.data[0] = 45;
        invoke(&m, &mut reuse, &ix, "g9 reused digest reclaim");
        assert_eq!(reuse[8].1, tomb, "lifecycle g9 reused digest swept the tombstone");
        assert_eq!(reuse[1].1.lamports, payer_before, "lifecycle g9 reused digest stake");
        assert_eq!(reuse[11].1.lamports, float_before + held, "lifecycle g9 reused digest stake");
        println!("G9_UNBOUND stake_forfeit={stake_lam} float_gain={held}");
    }

    // G2: close requires an attached session whose bound nullifier is this hash. Matching the
    // stored bytes is not enough while the session is still unattached.
    {
        let mut bad = accounts.clone();
        bad[5].1.data[META_OFF + 40..META_OFF + 72].copy_from_slice(&nfhash);
        assert_eq!(bad[5].1.data[META_OFF], 0);
        bad[8].1.owner = program();
        bad[8].1.lamports = m.sysvars.rent.minimum_balance(33);
        bad[8].1.data = vec![2u8; 33];
        let session_key = bad[5].0;
        bad[8].1.data[1..33].copy_from_slice(session_key.as_ref());
        let mut ix = lifecycle.clone();
        ix.data[0] = 42;
        let sess = bad[5].1.data.clone();
        control(&m, &bad, &ix, 82);
        assert_eq!(bad[5].1.data, sess, "lifecycle guard 82 missing");
    }

    // G17: the proof's nullifier must be the one declared at birth. A session that declared another hash
    // (and so was judged "not late" against it) cannot attach this proof.
    {
        let mut bad = accounts.clone();
        bad[5].1.data[META_OFF + 40] ^= 1;
        let r = exec(&m, &lifecycle, &bad);
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(180))", "lifecycle g17 attach declared nullifier");
    }

    // Guard 67: the session pin is the pool root at stamp. A different root cannot attach.
    {
        let mut bad = accounts.clone();
        bad[5].1.data[META_OFF + 4] ^= 1;
        control(&m, &subset(&bad, &lifecycle), &lifecycle, 67);
    }

    // P1a rest-exact-formula (DESIGN 5.0b): before attach the promise is rent(12,800) - rent(actual input), since the
    // main flow prefunds no phase-1 role. Zero only for a maximum-size input.
    {
        let promise = rd_u64(&accounts[5].1.data, META_OFF + 151);
        let want = m.sysvars.rent.minimum_balance(12_800) - m.sysvars.rent.minimum_balance(accounts[2].1.data.len());
        assert_eq!(promise, want, "lifecycle p1a rest-exact-formula");
        assert!(accounts[2].1.data.len() < 12_800 && promise > 0, "lifecycle p1a rest-exact-formula surplus");
        println!("REST-EXACT promise before attach {promise} = rent(12800) - rent({})", accounts[2].1.data.len());
    }
    // G3 on attach: a lamport donated to the input is surplus, not part of the outstanding return.
    {
        let mut donated = accounts.clone();
        let input_lam = donated[2].1.lamports;
        let progress_lam = donated[3].1.lamports;
        let output_lam = donated[4].1.lamports;
        donated[2].1.lamports += 1;
        let out0 = rd_u64(&donated[11].1.data, 9);
        let res0 = rd_u64(&donated[11].1.data, 1);
        let promise0 = rd_u64(&donated[5].1.data, META_OFF + 151);
        let float0 = donated[11].1.lamports;
        invoke(&m, &mut donated, &lifecycle, "donation desync");
        assert_eq!(rd_u64(&donated[11].1.data, 9), out0 - input_lam - progress_lam - output_lam, "lifecycle donation desync");
        // P1a attach-release-exact: the phase-1 rent comes home as free float and the leftover promise is released.
        assert_eq!(rd_u64(&donated[11].1.data, 1), res0 - promise0, "lifecycle p1a attach-release-exact reserved");
        assert_eq!(rd_u64(&donated[5].1.data, META_OFF + 151), 0, "lifecycle p1a attach-release-exact promise");
        assert_eq!(donated[11].1.lamports, float0 + input_lam + progress_lam + output_lam + 1, "lifecycle donation desync");
    }

    // Kept for the G14 block, which runs after the older lost-race tests so their mutants fail there first.
    let g14_pre = accounts.clone();
    let g14_attach = lifecycle.clone();

    // P1a q-unattached-23: op 23 needs an attached session.
    {
        // P1b: this session is born capped (mode 2), so the row runs on a direct-mode copy to reach the attach check.
        let ix = full_query_ix(0, &digest, &keys, &bumps, payer, true, &[]);
        let mut d0 = accounts.clone();
        d0[5].1.data[MODE_OFF] = 0;
        let r = exec(&m, &ix, &d0);
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(23))", "lifecycle p1a q-unattached-23");
        // P1b q-unattached-24 / q-unattached-25.
        let w = fs::read(format!("{}/cap/tree-0.bin", bundle_base(packed))).unwrap();
        let ix = cap_ix(25, 0, &digest, &keys, &bumps, payer, true, &w);
        assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(Custom(25))", "lifecycle p1b q-unattached-25");
        let ix = cap_ix(24, 0, &digest, &keys, &bumps, payer, true, &[0u8; 64]);
        assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(Custom(24))", "lifecycle p1b q-unattached-24");
    }
    // Attach (op 39) + 42 full-path queries (P1a: no cache)
    cu.push(invoke(&m, &mut accounts, &lifecycle, "attach"));
    unchanged(&m, &accounts, &lifecycle, "attach");
    assert!(accounts[2..5].iter().all(|(_, a)| a.lamports == 0 && a.data.is_empty()));
    // G16: a System transfer into a phase-1 PDA that attach closed does not stop an attach resend.
    // A phase-1 role still owned by the program does (a state no op reaches after attach).
    {
        let gift = m.sysvars.rent.minimum_balance(0);
        let mut don = accounts.clone();
        don[2].1.lamports = gift;
        unchanged(&m, &don, &lifecycle, "g16 resend after donation");
        let mut live = accounts.clone();
        live[3].1 = Account { lamports: gift, data: vec![0u8; 8], owner: program(), executable: false, rent_epoch: u64::MAX };
        let r = exec(&m, &lifecycle, &live);
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(114))", "lifecycle g16 live phase-1 role");
        println!("G16 resend donation={gift} ok; program-owned phase-1 role refused 114");
    }
    let session_rent = m.sysvars.rent.minimum_balance(sizes[3]);
    assert_eq!(accounts[11].1.lamports, float_start - session_rent);
    {
        let ix = create(0, pre(0));
        control(&m, &subset(&accounts, &ix), &ix, 56);
    }
    // P1a dead-role-4 (after attach).
    {
        let ix = create(4, pre(4));
        control(&m, &subset(&accounts, &ix), &ix, 27);
    }
    // attach-release-exact on the main chain: nothing of this session is reserved after attach; only the session is outstanding.
    assert_eq!(rd_u64(&accounts[11].1.data, 1), 0, "lifecycle p1a attach-release-exact reserved");
    assert_eq!(rd_u64(&accounts[11].1.data, 9), session_rent, "lifecycle p1a attach-release-exact outstanding");
    lifecycle.data[0] = 40;
    control(&m, &accounts, &lifecycle, 15);
    let mut query_total = 0u64;
    let mut max = 0u64;
    let mut proof_stream_bytes = SETUP_FRAME_BYTES;
    // P1a full-path rows, kept on a copy set to direct mode (0): what a direct (unrelayed) session does.
    let mut direct = accounts.clone();
    direct[5].1.data[MODE_OFF] = 0;
    let mut full_total = 0u64;
    for q in 0..42u8 {
        let payload = fs::read(format!("{packed}/query-{q:02}.bin")).unwrap();
        proof_stream_bytes += payload.len();
        let frame = pool_stmt::wire::encode(&payload, 4804).unwrap();
        for (i, chunk) in frame.chunks(3600).enumerate() {
            let ix = upload(5, i * 3600, chunk);
            let mut sub = subset(&direct, &ix);
            invoke(&m, &mut sub, &ix, &format!("upload-query-{q}-{i}"));
            merge(&mut direct, sub);
        }
        let query_ix = |signer: Pubkey, signs: bool| -> Instruction { full_query_ix(q, &digest, &keys, &bumps, signer, signs, &[]) };
        if q == 0 {
            control(&m, &subset(&direct, &query_ix(attacker, true)), &query_ix(attacker, true), 44);
            control(&m, &subset(&direct, &query_ix(payer, false)), &query_ix(payer, false), 45);
            assert_eq!(direct[5].1.data[MODE_OFF], 0, "lifecycle p1a mode unset before the first query");
            // mode-unknown: capped (2, P1b) and unknown (3) sessions are refused by op 23.
            for mode in [2u8, 3, 255] {
                let mut bad = direct.clone();
                bad[5].1.data[MODE_OFF] = mode;
                let r = exec(&m, &query_ix(payer, true), &bad);
                assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(23))", "lifecycle p1a mode-unknown {mode}");
            }
            // A cached suite's session is refused by op 23.
            {
                let mut bad = direct.clone();
                bad[5].1.data[META_OFF + 1] = 2;
                bad[5].1.data[META_OFF + 104..META_OFF + 106].copy_from_slice(&3072u16.to_le_bytes());
                let r = exec(&m, &query_ix(payer, true), &bad);
                assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(23))", "lifecycle p1a cached session on op 23");
            }
            // Query index past the suite's count.
            {
                let ix = full_query_ix(42, &digest, &keys, &bumps, payer, true, &[]);
                let r = exec(&m, &ix, &direct);
                assert_eq!(format!("{:?}", r.raw_result), "Err(InvalidInstructionData)", "lifecycle p1a q range");
            }
            // Split payload: the buffer holds a prefix and the instruction carries the rest. Same receipt as one piece.
            {
                let mut split = direct.clone();
                let cut = 3000;
                let head = pool_stmt::wire::encode(&payload[..cut], 4804).unwrap();
                for (i, chunk) in head.chunks(3600).enumerate() {
                    let ix = upload(5, i * 3600, chunk);
                    let mut sub = subset(&split, &ix);
                    invoke(&m, &mut sub, &ix, &format!("p1a-split-upload-{i}"));
                    merge(&mut split, sub);
                }
                let ix = full_query_ix(0, &digest, &keys, &bumps, payer, true, &payload[cut..]);
                let r = exec(&m, &ix, &split);
                assert!(r.raw_result.is_ok(), "lifecycle p1a split payload: {:?}", r.raw_result);
                let mut whole = direct.clone();
                invoke(&m, &mut whole, &query_ix(payer, true), "p1a-whole");
                let sess = r.get_account(&keys[3]).unwrap();
                assert_eq!(&sess.data[..32], &whole[5].1.data[..32], "lifecycle p1a split payload receipt");
                assert_eq!(sess.data[MODE_OFF], 1, "lifecycle p1a mode full after op 23");
                // A tampered tail fails verification (Custom 20) and commits nothing.
                let mut bad_tail = payload[cut..].to_vec();
                let last = bad_tail.len() - 1;
                bad_tail[last] ^= 1;
                let ix = full_query_ix(0, &digest, &keys, &bumps, payer, true, &bad_tail);
                let r = exec(&m, &ix, &split);
                assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(20))", "lifecycle p1a tampered tail");
            }
        }
        let ix = query_ix(payer, true);
        let used = invoke(&m, &mut direct, &ix, &format!("query-{q}"));
        full_total += used;
        unchanged(&m, &subset(&direct, &ix), &ix, "query");
        assert_eq!(direct[5].1.data[MODE_OFF], 1, "lifecycle p1a mode full after op 23");
    }
    // P1a full path: the setup frame plus 42 unpruned queries of at most 4,800 B each.
    assert!(proof_stream_bytes <= SETUP_FRAME_BYTES + 42 * 4_800);
    println!("FULL-PATH 42 queries total CU {full_total}");
    // q1-25-after-23: a full-path session cannot switch to caps.
    {
        let w = fs::read(format!("{}/cap/tree-0.bin", bundle_base(packed))).unwrap();
        let ix = cap_ix(25, 0, &digest, &keys, &bumps, payer, true, &w);
        assert_eq!(format!("{:?}", exec(&m, &ix, &direct).raw_result), "Err(Custom(25))", "lifecycle p1b q1-25-after-23");
    }

    // ---- P1b: the relayed session (mode 2) seals five cap trees (op 25), then 42 capped queries (op 24).
    let capbase = bundle_base(packed).to_string();
    // relayed-born-capped: op 23 is refused for a capped session (also q1-23-after-25 below, after a seal).
    {
        let ix = full_query_ix(0, &digest, &keys, &bumps, payer, true, &[]);
        assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(Custom(23))", "lifecycle p1b relayed-born-capped op 23");
    }
    // cap-bits-24: no capped query before all five trees are sealed.
    let q0 = fs::read(format!("{capbase}/capped/query-00.bin")).unwrap();
    {
        let ix = cap_ix(24, 0, &digest, &keys, &bumps, payer, true, &q0);
        assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(Custom(24))", "lifecycle p1b cap-bits-24 none");
    }
    for t in 0..5u8 {
        let w = fs::read(format!("{capbase}/cap/tree-{t}.bin")).unwrap();
        let seal = |signer: Pubkey, signs: bool, bytes: &[u8]| cap_ix(25, t, &digest, &keys, &bumps, signer, signs, bytes);
        if t == 0 {
            control(&m, &subset(&accounts, &seal(attacker, true, &w)), &seal(attacker, true, &w), 44);
            control(&m, &subset(&accounts, &seal(payer, false, &w)), &seal(payer, false, &w), 45);
            // seal-malformed: a flipped node, a short proof, a long proof, a ragged length, a tree out of range.
            let mut flip = w.clone(); flip[40] ^= 1;
            assert_eq!(format!("{:?}", exec(&m, &seal(payer, true, &flip), &accounts).raw_result), "Err(Custom(25))", "lifecycle p1b seal-malformed flip");
            assert_eq!(format!("{:?}", exec(&m, &seal(payer, true, &w[..w.len() - 32]), &accounts).raw_result), "Err(Custom(25))", "lifecycle p1b seal-malformed short");
            let mut long = w.clone(); long.extend([7u8; 32]);
            assert_eq!(format!("{:?}", exec(&m, &seal(payer, true, &long), &accounts).raw_result), "Err(Custom(25))", "lifecycle p1b seal-malformed long");
            assert_eq!(format!("{:?}", exec(&m, &seal(payer, true, &w[..w.len() - 1]), &accounts).raw_result), "Err(InvalidInstructionData)", "lifecycle p1b seal-malformed ragged");
            let ix = cap_ix(25, 5, &digest, &keys, &bumps, payer, true, &w);
            assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(InvalidInstructionData)", "lifecycle p1b seal tree range");
            // Another tree's proof does not seal this tree.
            let w1 = fs::read(format!("{capbase}/cap/tree-1.bin")).unwrap();
            assert_eq!(format!("{:?}", exec(&m, &seal(payer, true, &w1), &accounts).raw_result), "Err(Custom(25))", "lifecycle p1b seal wrong tree");
            // mode-unknown for op 25: full (1) and unknown (3, 255) sessions are refused.
            for mode in [1u8, 3, 255] {
                let mut bad = accounts.clone();
                bad[5].1.data[MODE_OFF] = mode;
                assert_eq!(format!("{:?}", exec(&m, &seal(payer, true, &w), &bad).raw_result), "Err(Custom(25))", "lifecycle p1b mode-unknown 25 {mode}");
            }
            // mode-rollback: a direct (mode 0) session whose first seal fails stays unset.
            {
                let mut d0 = accounts.clone();
                d0[5].1.data[MODE_OFF] = 0;
                let r = exec(&m, &seal(payer, true, &flip), &d0);
                assert!(r.raw_result.is_err(), "lifecycle p1b mode-rollback");
                assert_eq!(r.get_account(&keys[3]).unwrap().data[MODE_OFF], 0, "lifecycle p1b mode-rollback");
                // A direct session's first good seal commits it to capped.
                let r = exec(&m, &seal(payer, true, &w), &d0);
                assert!(r.raw_result.is_ok(), "lifecycle p1b direct seal: {:?}", r.raw_result);
                assert_eq!(r.get_account(&keys[3]).unwrap().data[MODE_OFF], 2, "lifecycle p1b direct seal sets capped");
            }
        }
        let ix = seal(payer, true, &w);
        let used = invoke(&m, &mut accounts, &ix, &format!("seal-{t}"));
        query_total += used;
        max = max.max(used);
        assert_eq!(accounts[5].1.data[CAP_BITS_OFF], (1u8 << (t + 1)) - 1, "lifecycle p1b cap bit {t}");
        assert_eq!(accounts[5].1.data[MODE_OFF], 2, "lifecycle p1b mode capped after op 25");
        // seal-dup: a sealed tree is refused, even with the identical proof.
        assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(Custom(25))", "lifecycle p1b seal-dup");
        if t == 0 {
            // Guard 87: no buffer write once a tree is sealed (the nodes live in the buffer).
            let ix = upload(5, 0, &[1u8; 32]);
            control(&m, &subset(&accounts, &ix), &ix, 87);
            // q1-23-after-25.
            let ix = full_query_ix(0, &digest, &keys, &bumps, payer, true, &[]);
            assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(Custom(23))", "lifecycle p1b q1-23-after-25");
        }
        if t < 4 {
            let ix = cap_ix(24, 0, &digest, &keys, &bumps, payer, true, &q0);
            assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(Custom(24))", "lifecycle p1b cap-bits-24 {t}");
        }
    }
    let mut capped_bytes = 0usize;
    for q in 0..42u8 {
        let bytes = fs::read(format!("{capbase}/capped/query-{q:02}.bin")).unwrap();
        capped_bytes += bytes.len();
        let query_ix = |signer: Pubkey, signs: bool, b: &[u8]| cap_ix(24, q, &digest, &keys, &bumps, signer, signs, b);
        if q == 0 {
            control(&m, &subset(&accounts, &query_ix(attacker, true, &bytes)), &query_ix(attacker, true, &bytes), 44);
            control(&m, &subset(&accounts, &query_ix(payer, false, &bytes)), &query_ix(payer, false, &bytes), 45);
            for off in [50, bytes.len() / 2, bytes.len() - 20] {
                let mut bad = bytes.clone(); bad[off] ^= 1;
                assert_eq!(format!("{:?}", exec(&m, &query_ix(payer, true, &bad), &accounts).raw_result), "Err(Custom(20))", "lifecycle p1b capped tamper {off}");
            }
            // A sealed node changed in the buffer (a state no op reaches) fails the query.
            {
                let mut bad = accounts.clone();
                bad[7].1.data[8] ^= 1;
                assert_eq!(format!("{:?}", exec(&m, &query_ix(payer, true, &bytes), &bad).raw_result), "Err(Custom(20))", "lifecycle p1b capped node");
            }
            // Another index's capped query is not this one.
            let other = fs::read(format!("{capbase}/capped/query-01.bin")).unwrap();
            assert_eq!(format!("{:?}", exec(&m, &query_ix(payer, true, &other), &accounts).raw_result), "Err(Custom(20))", "lifecycle p1b capped wrong index");
            let ix = cap_ix(24, 42, &digest, &keys, &bumps, payer, true, &bytes);
            assert_eq!(format!("{:?}", exec(&m, &ix, &accounts).raw_result), "Err(InvalidInstructionData)", "lifecycle p1b capped q range");
            for mode in [0u8, 1, 3, 255] {
                let mut bad = accounts.clone();
                bad[5].1.data[MODE_OFF] = mode;
                assert_eq!(format!("{:?}", exec(&m, &query_ix(payer, true, &bytes), &bad).raw_result), "Err(Custom(24))", "lifecycle p1b mode-unknown 24 {mode}");
            }
        }
        let ix = query_ix(payer, true, &bytes);
        let used = invoke(&m, &mut accounts, &ix, &format!("capped-query-{q}"));
        query_total += used;
        max = max.max(used);
        unchanged(&m, &subset(&accounts, &ix), &ix, "capped query");
    }
    proof_stream_bytes = SETUP_FRAME_BYTES + capped_bytes;
    println!("CAPPED 5 seals + 42 queries total CU {query_total}, max {max}, capped query bytes {capped_bytes}");
    // cap-bits-40 / cap-bits-41: every receipt is set, but a missing tree bit still blocks finalize and payout.
    for t in 0..5u8 {
        let mut bad = accounts.clone();
        bad[5].1.data[CAP_BITS_OFF] &= !(1u8 << t);
        for op in [40u8, 41] {
            let mut fin = lifecycle.clone();
            fin.data[0] = op;
            control(&m, &subset(&bad, &fin), &fin, 15);
        }
    }
    let ready = accounts.clone();

    // Reclaim (op 45)
    let mut reclaim = base.clone();
    reclaim.data = lifecycle.data.clone();
    reclaim.data[0] = 45;
    reclaim.accounts[1].is_signer = false;
    m.sysvars.clock.slot = 100 + 9_000;
    control(&m, &ready, &reclaim, 81);
    m.sysvars.clock.slot = 100 + 9_001;
    {
        let mut r = ready.clone();
        let f0 = r[11].1.lamports;
        let pool0 = r[0].1.lamports;
        let held: u64 = r[2..8].iter().map(|(_, a)| a.lamports).sum();
        invoke(&m, &mut r, &reclaim, "reclaim-timeout");
        assert_eq!(r[0].1.lamports, pool0, "lifecycle reclaim paid K");
        assert_eq!(r[11].1.lamports, f0 + held);
        // G8: attach closed the input PDA. A System transfer into it must not stop the reclaim.
        let mut don = ready.clone();
        assert!(don[2].1.data.is_empty() && don[2].1.owner == Pubkey::default(), "g8 input not closed by attach");
        let gift = m.sysvars.rent.minimum_balance(0);
        don[2].1.lamports = gift;
        invoke(&m, &mut don, &reclaim, "g8 donated reclaim");
        assert_eq!(don[2].1.lamports, gift, "lifecycle g8 reclaim took the donation");
        assert!(don[5].1.data.is_empty(), "lifecycle g8 reclaim left the session");
        assert_eq!(rd_u64(&don[11].1.data, 1), rd_u64(&r[11].1.data, 1), "lifecycle g8 reclaim counters");
        assert_eq!(rd_u64(&don[11].1.data, 9), rd_u64(&r[11].1.data, 9), "lifecycle g8 reclaim counters");
        assert_eq!(rd_u64(&don[11].1.data, 1), 0, "lifecycle g8 reclaim counters");
        assert_eq!(rd_u64(&don[11].1.data, 9), 0, "lifecycle g8 reclaim counters");
        assert_eq!(don[11].1.lamports, f0 + held, "lifecycle g8 reclaim float");
    }
    m.sysvars.clock.slot = 100;

    // G9: an attached session on a reused digest binds the nullifier that already paid, but op 40
    // refuses to finalize it. Its stake is forfeit on an early reclaim and on close.
    {
        assert_eq!(ready[5].1.data[META_OFF], 1, "g9 session must be attached");
        assert_eq!(ready[5].1.data[META_OFF + 159], 0, "g9 session must not be finalized");
        let mut reuse = ready.clone();
        let session_key = reuse[5].0;
        reuse[8].1 = Account {
            lamports: m.sysvars.rent.minimum_balance(33),
            data: { let mut d = vec![2u8; 33]; d[1..33].copy_from_slice(session_key.as_ref()); d },
            owner: program(),
            executable: false,
            rent_epoch: u64::MAX,
        };
        let tomb = reuse[8].1.clone();
        let stake_lam = reuse[7].1.lamports;
        let payer_before = reuse[1].1.lamports;
        let mut fin = lifecycle.clone();
        fin.data[0] = 40;
        control(&m, &reuse, &fin, 24);
        for op in [45u8, 42u8] {
            let mut r = reuse.clone();
            let float_before = r[11].1.lamports;
            let held: u64 = r[2..8].iter().map(|(_, a)| a.lamports).sum();
            let mut ix = lifecycle.clone();
            ix.data[0] = op;
            invoke(&m, &mut r, &ix, &format!("g9 reused attached op {op}"));
            assert_eq!(r[1].1.lamports, payer_before, "lifecycle g9 reused attached stake op {op}");
            assert_eq!(r[11].1.lamports, float_before + held, "lifecycle g9 reused attached stake op {op}");
            assert_eq!(r[8].1, tomb, "lifecycle g9 reused attached tombstone op {op}");
            assert!(r[5].1.data.is_empty(), "lifecycle g9 reused attached session op {op}");
            assert_eq!(rd_u64(&r[11].1.data, 1), 0, "lifecycle g9 reused attached counters op {op}");
            assert_eq!(rd_u64(&r[11].1.data, 9), 0, "lifecycle g9 reused attached counters op {op}");
        }
        println!("G9_ATTACHED stake_forfeit={stake_lam}");
    }

    // Guards on finalize (op 40), including stale root (guard 64) & unwritten zero-root rejection!
    // P1a: guard 16 (cache shape) is gone with the cache; guard 15 is the completion check.
    for id in [1u32, 2, 3, 4, 5, 9, 13, 15, 18, 21, 22] {
        let mut bad = ready.clone();
        let mut ix = lifecycle.clone();
        match id {
            1 => { ix.data.pop(); }
            2 => ix.accounts[1].is_signer = false,
            3 => bad[0].1.owner = Pubkey::new_unique(),
            4 => { ix.accounts[8].pubkey = Pubkey::new_unique(); bad[8].0 = ix.accounts[8].pubkey; }
            // reviewer F3 option (b): op 40 pins only the session and the stake, so the wrong role is the stake (a[7]).
            5 => { ix.accounts[7].pubkey = Pubkey::new_unique(); bad[7].0 = ix.accounts[7].pubkey; }
            9 => bad[5].1.owner = Pubkey::new_unique(),
            13 => { bad[5].1.data.clear(); }
            15 => { bad[5].1.data[41 * 32..42 * 32].fill(0); }
            18 => {
                ix.data[33] ^= 1;
                let key = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &ix.data[33..65]], &program()).0;
                bad[8].0 = key;
                ix.accounts[8].pubkey = key;
            }
            21 => { ix.accounts[9].pubkey = Pubkey::new_unique(); bad[9].0 = ix.accounts[9].pubkey; }
            22 => { ix.accounts[10].pubkey = Pubkey::new_unique(); bad[10].0 = ix.accounts[10].pubkey; }
            _ => unreachable!(),
        }
        control(&m, &bad, &ix, id);
    }
    // Pool version mismatch -> guard 19
    {
        let mut bad = ready.clone();
        bad[0].1.data[0] = 2;
        control(&m, &bad, &lifecycle, 19);
    }
    // The ring is not an admission check. Overwriting every slot still finalizes.
    {
        let mut rolled = ready.clone();
        for s in 0..ROOT_RING_LEN {
            rolled[12].1.data[RING_OFF + s * 36..RING_OFF + (s + 1) * 36].fill(0x55);
        }
        wr_u32(&mut rolled[12].1.data, 12, 300);
        let r = exec(&m, &lifecycle, &rolled);
        assert!(r.raw_result.is_ok(), "pinned root rejected after ring rollover: {:?}", r.raw_result);
    }
    // Guard 68: the pin dies at created + TIMEOUT_SLOTS. Slot 100 + 9001 is one past the hour.
    {
        m.sysvars.clock.slot = 100 + 9_001;
        control(&m, &ready, &lifecycle, 68);
        m.sysvars.clock.slot = 100;
    }

    // Op 41 before the session is marked finalized.
    {
        let mut early = lifecycle.clone();
        early.data[0] = 41;
        control(&m, &ready, &early, 69);
    }

    // r3 D1: a program-owned recipient (its key holder ran System `assign`, or it is a PDA of this program, after
    // the relayer admitted the job). Op 41 on the finalized session does not fail and pays nothing: it sets the
    // unpayable bit in the session. Op 45 returns the stake on that bit, whoever owns the recipient by then.
    {
        let apply = |base: &Vec<(Pubkey, Account)>, r: &mollusk_svm::result::InstructionResult| {
            let mut next = base.clone();
            for (k, acc) in next.iter_mut() {
                if let Some(u) = r.get_account(k) { *acc = u.clone(); }
            }
            next
        };
        let mut owned = ready.clone();
        owned[9].1.owner = program();
        let pool_before = owned[0].1.lamports;
        let recip_before = owned[9].1.lamports;
        let mut pay = lifecycle.clone();
        pay.data[0] = 41;
        // Before op 40 nothing is recorded: guard 69, as for any recipient.
        control(&m, &owned, &pay, 69);
        let r = exec(&m, &lifecycle, &owned);
        assert!(r.raw_result.is_ok(), "lifecycle d1 owned-recipient finalize: {:?}", r.raw_result);
        let fin = apply(&owned, &r);
        assert_eq!(fin[5].1.data[META_OFF + 159], 1, "lifecycle d1 owned-recipient finalize flag");
        assert_eq!(fin[5].1.data[LATE_ATTACH_OFF], 0, "lifecycle d1 finalize recorded unpayable");
        // Past the deadline op 41 records nothing (guard 68).
        m.sysvars.clock.slot = 100 + 9_001;
        control(&m, &fin, &pay, 68);
        m.sysvars.clock.slot = 100;
        let r = exec(&m, &pay, &fin);
        assert!(r.raw_result.is_ok(), "lifecycle d1 owned-recipient op 41: {:?}", r.raw_result);
        let flagged = apply(&fin, &r);
        assert_eq!(flagged[5].1.data[LATE_ATTACH_OFF], 2, "lifecycle d1 unpayable bit");
        assert_eq!(flagged[0].1.lamports, pool_before, "owned recipient debited the pool");
        assert_eq!(flagged[9].1.lamports, recip_before, "owned recipient was paid");
        assert_eq!(flagged[1].1.lamports, fin[1].1.lamports, "owned recipient paid the payer");
        assert_eq!(flagged[11].1, fin[11].1, "owned recipient changed the float");
        assert_eq!(flagged[12].1, fin[12].1, "owned recipient changed the note tree");
        assert!(flagged[8].1.data.is_empty() && flagged[8].1.owner == Pubkey::default(), "owned recipient left a nullifier");
        println!("D1 owned-recipient op=41 cu={} (records unpayable, pays nothing)", r.compute_units_consumed);
        let mut rec = lifecycle.clone();
        rec.data[0] = 45;
        let stake_lam = fin[7].1.lamports;
        assert!(stake_lam > 0, "d1 stake missing");
        let payer_before = fin[1].1.lamports;
        let float_before = fin[11].1.lamports;
        let held: u64 = fin[2..8].iter().map(|(_, a)| a.lamports).sum();
        // The toggle: the recipient's key holder hands the account back to System before the relayer's op 45.
        // The record decides, so the stake still returns. The payer signs before the deadline; anyone may after.
        for toggled in [false, true] {
            for (who, signs, slot) in [("payer early", true, 100u64), ("anyone late", false, 100 + 9_001)] {
                m.sysvars.clock.slot = slot;
                let mut ix = rec.clone();
                ix.accounts[1].is_signer = signs;
                let mut r = flagged.clone();
                if toggled { r[9].1.owner = Pubkey::default(); }
                let tag = format!("{who}, toggled={toggled}");
                invoke(&m, &mut r, &ix, &format!("d1 owned-recipient reclaim {tag}"));
                assert_eq!(r[1].1.lamports, payer_before + stake_lam, "lifecycle d1 owned-recipient stake back ({tag})");
                assert_eq!(r[11].1.lamports, float_before + held - stake_lam, "lifecycle d1 owned-recipient float ({tag})");
                assert!(r[5].1.data.is_empty(), "lifecycle d1 owned-recipient session ({tag})");
                assert!(r[8].1.data.is_empty() && r[8].1.owner == Pubkey::default(), "lifecycle d1 owned-recipient note spent ({tag})");
                assert_eq!(r[0].1.lamports, pool_before, "lifecycle d1 owned-recipient pool ({tag})");
                assert_eq!(r[9].1.lamports, recip_before, "lifecycle d1 owned-recipient recipient ({tag})");
                assert_eq!((rd_u64(&r[11].1.data, 1), rd_u64(&r[11].1.data, 9)), (0, 0), "lifecycle d1 owned-recipient counters ({tag})");
                println!("D1 owned-recipient op=45 {tag} stake_back={stake_lam} float_gain={}", held - stake_lam);
            }
        }
        m.sysvars.clock.slot = 100;
        // A stranger still waits for the deadline (guard 81): this is no new early path.
        let mut stranger = rec.clone();
        stranger.accounts[1].is_signer = false;
        control(&m, &flagged, &stranger, 81);
        // Finalized, the recipient is owned by this program, but op 41 never recorded it: forfeit. Op 45 does not
        // read the owner, so the reverse toggle (assign just before op 45) gains nothing.
        {
            let mut r = fin.clone();
            let (p0, f0) = (r[1].1.lamports, r[11].1.lamports);
            m.sysvars.clock.slot = 100 + 9_001;
            invoke(&m, &mut r, &stranger, "d1 unrecorded owned-recipient reclaim");
            assert_eq!(r[1].1.lamports, p0, "lifecycle d1 unrecorded owned-recipient forfeit");
            assert_eq!(r[11].1.lamports, f0 + held, "lifecycle d1 unrecorded owned-recipient forfeit");
            m.sysvars.clock.slot = 100;
        }
        // The payer did not finish in time (never finalized): the stake is forfeit even with an owned recipient.
        {
            let mut r = owned.clone();
            let (p0, f0) = (r[1].1.lamports, r[11].1.lamports);
            let held: u64 = r[2..8].iter().map(|(_, a)| a.lamports).sum();
            invoke(&m, &mut r, &rec, "d1 unfinalized owned-recipient reclaim");
            assert_eq!(r[1].1.lamports, p0, "lifecycle d1 unfinalized owned-recipient forfeit");
            assert_eq!(r[11].1.lamports, f0 + held, "lifecycle d1 unfinalized owned-recipient forfeit");
        }
        // Finalized, the recipient was payable, and the payer let the deadline pass: forfeit, as before.
        {
            let r = exec(&m, &lifecycle, &ready);
            assert!(r.raw_result.is_ok(), "lifecycle d1 payable finalize: {:?}", r.raw_result);
            let mut ok = apply(&ready, &r);
            assert_eq!(ok[5].1.data[META_OFF + 159], 1, "lifecycle d1 payable finalize flag");
            let (p0, f0) = (ok[1].1.lamports, ok[11].1.lamports);
            let held: u64 = ok[2..8].iter().map(|(_, a)| a.lamports).sum();
            m.sysvars.clock.slot = 100 + 9_001;
            invoke(&m, &mut ok, &stranger, "d1 payable finalized reclaim");
            assert_eq!(ok[1].1.lamports, p0, "lifecycle d1 payable finalized forfeit");
            assert_eq!(ok[11].1.lamports, f0 + held, "lifecycle d1 payable finalized forfeit");
            m.sysvars.clock.slot = 100;
        }
        // The record does not block a later payout: handed back to System, the same session still pays.
        {
            let mut back = flagged.clone();
            back[9].1.owner = Pubkey::default();
            back[8].1.lamports = 1;
            let r = exec(&m, &pay, &back);
            assert!(r.raw_result.is_ok(), "lifecycle d1 payout after record: {:?}", r.raw_result);
            let paid = apply(&back, &r);
            assert_eq!(paid[8].1.data.first().copied(), Some(2), "lifecycle d1 payout after record: nullifier");
            assert!(paid[9].1.lamports > recip_before, "lifecycle d1 payout after record: recipient");
            // Op 42 on that paid session returns the stake: the unpayable bit is not the born-late bit.
            let mut close = lifecycle.clone();
            close.data[0] = 42;
            let mut c = paid.clone();
            let p0 = c[1].1.lamports;
            invoke(&m, &mut c, &close, "d1 close after record");
            assert_eq!(c[1].1.lamports, p0 + stake_lam, "lifecycle d1 close after record");
        }
        // Injected (op 41 records only on a finalized session): the bit alone, without finalize, returns nothing.
        {
            let mut inj = ready.clone();
            inj[5].1.data[LATE_ATTACH_OFF] = 2;
            let (p0, f0) = (inj[1].1.lamports, inj[11].1.lamports);
            let mut r = inj.clone();
            m.sysvars.clock.slot = 100 + 9_001;
            invoke(&m, &mut r, &stranger, "d1 unfinalized recorded reclaim");
            m.sysvars.clock.slot = 100;
            assert_eq!(r[1].1.lamports, p0, "lifecycle d1 unfinalized recorded forfeit");
            assert_eq!(r[11].1.lamports, f0 + held, "lifecycle d1 unfinalized recorded forfeit");
        }
    }

    // Finalize (op 40) + Payout (op 41: transfers 0.5 SOL + appends c_out to NoteTree!)
    accounts[8].1.lamports = 1;
    let refund_before = accounts[1].1.lamports;
    let rent_total: u64 = accounts[2..8].iter().map(|(_, a)| a.lamports).sum();
    // ---- Freeze 2 P2: the deadline is the session's own (tail, Config's value at birth), not a constant.
    {
        let mut pay = lifecycle.clone();
        pay.data[0] = 41;
        let mut rec = base.clone();
        rec.data = lifecycle.data.clone();
        rec.data[0] = 45;
        rec.accounts[1].is_signer = false;
        let mut short = accounts.clone();
        short[5].1.data[DEADLINE_TAIL_OFF..DEADLINE_TAIL_OFF + 2].copy_from_slice(&750u16.to_le_bytes());
        // deadline-payout: finalize at created + d succeeds, at d + 1 fails; finalize before expiry then pay after fails.
        m.sysvars.clock.slot = 100 + 750;
        let r = exec(&m, &lifecycle, &short);
        assert!(r.raw_result.is_ok(), "lifecycle p2 deadline-payout at d: {:?}", r.raw_result);
        let fin = r.resulting_accounts;
        m.sysvars.clock.slot = 100 + 751;
        control(&m, &short, &lifecycle, 68);
        control(&m, &fin, &pay, 68);
        // deadline-reclaim: a stranger at d is refused, at d + 1 succeeds.
        m.sysvars.clock.slot = 100 + 750;
        control(&m, &short, &rec, 81);
        m.sysvars.clock.slot = 100 + 751;
        let r = exec(&m, &rec, &short);
        assert!(r.raw_result.is_ok(), "lifecycle p2 deadline-reclaim at d+1: {:?}", r.raw_result);
        // deadline-birth-snapshot at payout and reclaim: a shorter Config deadline does not shorten this session.
        let mut cfgch = accounts.clone();
        cfgch[13].1.data[168..170].copy_from_slice(&750u16.to_le_bytes());
        let r = exec(&m, &lifecycle, &cfgch);
        assert!(r.raw_result.is_ok(), "lifecycle p2 deadline-birth-snapshot payout: {:?}", r.raw_result);
        control(&m, &cfgch, &rec, 81);
        // tail layout: unknown version or mode fails closed at finalize and reclaim.
        for (off, v) in [(LAYOUT_OFF, 1u8), (LAYOUT_OFF, 3), (MODE_OFF, 3)] {
            let mut bad = accounts.clone();
            bad[5].1.data[off] = v;
            m.sysvars.clock.slot = 100;
            control(&m, &bad, &lifecycle, 89);
            m.sysvars.clock.slot = 100 + 9_001;
            control(&m, &bad, &rec, 89);
        }
        // config-version: a version-1 Config is refused.
        let mut v1 = accounts.clone();
        v1[13].1.data[0] = 1;
        m.sysvars.clock.slot = 100;
        control(&m, &v1, &lifecycle, 48);
        m.sysvars.clock.slot = 100;
    }
    cu.push(invoke(&m, &mut accounts, &lifecycle, "finalize"));
    unchanged(&m, &accounts, &lifecycle, "finalize");
    assert_eq!(rd_u64(&accounts[5].1.data, META_OFF + 160), 100_000, "lifecycle contrib snapshot missing");
    let finalized = accounts.clone();
    {
        let mut direct = finalized.clone();
        direct[5].1.data[META_OFF + 72..META_OFF + 104].copy_from_slice(payer.as_ref());
        let mut ix = lifecycle.clone();
        ix.data[0] = 41;
        ix.accounts[9].pubkey = payer;
        let r = exec(&m, &ix, &direct);
        assert!(r.raw_result.is_ok(), "lifecycle direct K: {:?}", r.raw_result);
        assert_eq!(r.return_data.len(), 10, "lifecycle direct K missing");
        let k = u64::from_le_bytes(r.return_data[2..10].try_into().unwrap());
        assert_eq!(k, 0, "lifecycle direct K missing");
    }
    // A public exit under the floor is rejected before the pool moves. The fixture itself is 0.5 SOL.
    {
        let mut tiny = finalized.clone();
        tiny[5].1.data[META_OFF + 106..META_OFF + 114].copy_from_slice(&1u64.to_le_bytes());
        let mut ix = lifecycle.clone();
        ix.data[0] = 41;
        control(&m, &tiny, &ix, 74);
    }
    // These three fire on payout, which is what creates the nullifier. Op 40 no longer does.
    for id in [23, 24, 25] {
        let mut bad = finalized.clone();
        let mut ix = lifecycle.clone();
        ix.data[0] = 41;
        match id {
            23 => bad[8].1.owner = Pubkey::new_unique(),
            24 => {
                bad[8].1.owner = program();
                bad[8].1.data = vec![1; 33];
                bad[8].1.data[1..33].copy_from_slice(Pubkey::new_unique().as_ref());
            }
            25 => {
                let session = bad[5].0;
                bad[8].1.owner = program();
                bad[8].1.data = vec![3; 33];
                bad[8].1.data[1..33].copy_from_slice(session.as_ref());
            }
            _ => unreachable!(),
        }
        control(&m, &bad, &ix, id);
    }

    lifecycle.data[0] = 41;
    {
        let mut poor = accounts.clone();
        poor[0].1.lamports = 499_999_999;
        arithmetic(&m, &poor, &lifecycle, "pool funds", "Err(InsufficientFunds)");
    }
    {
        let mut poor_rent = accounts.clone();
        poor_rent[0].1.lamports = 500_000_000 + pool_min - 1;
        arithmetic(&m, &poor_rent, &lifecycle, "pool rent floor", "Err(InsufficientFunds)");
    }
    // V7 rollover 7.1: the pending-slot rule (Custom 177) is gone. Pending deposits no longer block a payout.
    {
        let mut raced = accounts.clone();
        let next = rd_u32(&raced[12].1.data, 4);
        wr_u32(&mut raced[12].1.data, 16, pool_stmt::notetree::TREE_CAPACITY - next);
        let r = exec(&m, &lifecycle, &raced);
        assert!(r.raw_result.is_ok(), "v7 payout with every slot reserved: {:?}", r.raw_result);
    }
    // ---- V7 rollover, ops 40/41 (tree-rollover.md tests 1, 2, 4, 6, 10, 11): the payout at the last slot.
    {
        let cap = pool_stmt::notetree::TREE_CAPACITY;
        let (t1, _) = Pubkey::find_program_address(&[b"notetree-r4", &1u32.to_le_bytes()], &program());
        let open65 = |active: Pubkey, new: Pubkey| Instruction::new_with_bytes(program(), &[65], vec![
            AccountMeta::new(payer, true), AccountMeta::new_readonly(pool, false), AccountMeta::new(active, false),
            AccountMeta::new(new, false), AccountMeta::new_readonly(system, false)]);
        let at12 = |s: &[(Pubkey, Account)], k: Pubkey| -> (Vec<(Pubkey, Account)>, Instruction) {
            let mut x = s.to_vec();
            let acc = s.iter().find(|(q, _)| *q == k).unwrap().1.clone();
            x[12] = (k, acc);
            let mut ix = lifecycle.clone();
            ix.accounts[12].pubkey = k;
            (x, ix)
        };
        let mut last = accounts.clone();
        wr_u32(&mut last[12].1.data, 4, cap - 1);
        let t0_before = last[12].1.data.clone();
        // Test 2: no standby. The payout fails and changes nothing (no nullifier: the instruction rolls back).
        control(&m, &last, &lifecycle, 94);
        last.push((t1, Account::default()));
        let ox = open65(notetree_key, t1);
        let mut sub = subset(&last, &ox);
        invoke(&m, &mut sub, &ox, "v7-open-tree-1-payout");
        merge(&mut last, sub);
        // Test 6: tree 1 exists but is not active: op 41 refuses it; op 40 (validate only) accepts it.
        {
            let (x, ix) = at12(&last, t1);
            control(&m, &x, &ix, 99);
            let mut fin = ix.clone();
            fin.data[0] = 40;
            assert!(exec(&m, &fin, &x).raw_result.is_ok(), "v7 op 40 accepts any valid tree");
        }
        // Test 1: with the standby the same payout appends the last leaf, seals tree 0, makes tree 1 active.
        let pre_seal = last.clone();
        let count0 = rd_u64(&last[0].1.data, 84);
        let r = exec(&m, &lifecycle, &last);
        assert!(r.raw_result.is_ok(), "v7 sealing payout: {:?}", r.raw_result);
        let seal_cu = r.compute_units_consumed;
        for (k, a) in last.iter_mut() { if let Some(u) = r.get_account(k) { *a = u.clone(); } }
        let t0 = last[12].1.data.clone();
        assert_eq!((rd_u32(&t0, 4), t0[25], rd_u64(&t0, 28), rd_u32(&last[0].1.data, 100)), (cap, 1, m.sysvars.clock.slot, 1), "v7 payout seal");
        assert_eq!(rd_u64(&last[0].1.data, 84), count0 + 1, "v7 payout note_count");
        assert_ne!(t0[64..], t0_before[64..], "v7 last leaf written");
        // Test 4: the same nullifier again, now with tree 1 as the append tree: a resend that pays nothing and appends
        // nothing (the nullifier is spent; its seeds have no tree in them).
        {
            let (x, ix) = at12(&last, t1);
            unchanged(&m, &x, &ix, "v7 cross-tree second payout");
        }
        // Test 11: a session finalized while tree 0 was active pays after the seal: op 40 still accepts the sealed tree
        // 0, op 41 refuses it (sealed, not active) and appends into tree 1 instead.
        {
            let mut after = pre_seal.clone();
            after[12].1.data[25] = 1;
            wr_u32(&mut after[12].1.data, 4, cap);
            wr_u32(&mut after[0].1.data, 100, 1);
            let mut fin = lifecycle.clone();
            fin.data[0] = 40;
            assert!(exec(&m, &fin, &after).raw_result.is_ok(), "v7 op 40 on a sealed tree");
            control(&m, &after, &lifecycle, 99);
            // A forged pointer at the sealed tree still cannot append to it.
            let mut forged = after.clone();
            wr_u32(&mut forged[0].1.data, 100, 0);
            control(&m, &forged, &lifecycle, 99);
            let (x, ix) = at12(&after, t1);
            let r = exec(&m, &ix, &x);
            assert!(r.raw_result.is_ok(), "v7 payout into tree 1: {:?}", r.raw_result);
            let k1_cu = r.compute_units_consumed;
            let t1d = &r.get_account(&t1).unwrap().data;
            assert_eq!((rd_u32(t1d, 4), rd_u32(&r.get_account(&pool).unwrap().data, 100)), (1, 1), "v7 change in tree 1");
            assert_eq!(&r.get_account(&pool).unwrap().data[48..84], &c_out[..], "v7 change leaf in tree 1");
            println!("V7 ROLLOVER PAYOUT ROWS PASS: sealing payout CU {seal_cu}, payout into tree 1 CU {k1_cu}, legacy payout CU see LIFECYCLE payout");
        }
    }
    // G12: K counts signatures. One op 40 resend signed by the payer and the recipient adds 2.
    {
        let mut two = accounts.clone();
        let mut ix = lifecycle.clone();
        ix.data[0] = 40;
        ix.accounts[9].is_signer = true;
        assert_ne!(ix.accounts[9].pubkey, ix.accounts[1].pubkey);
        let before = u16::from_le_bytes(two[5].1.data[TX_COUNT_OFF..TX_COUNT_OFF + 2].try_into().unwrap());
        invoke(&m, &mut two, &ix, "g12 two-signer resend");
        let after = u16::from_le_bytes(two[5].1.data[TX_COUNT_OFF..TX_COUNT_OFF + 2].try_into().unwrap());
        assert_eq!(after, before + 2, "lifecycle g12 signature count");
    }
    {
        let mut padded = accounts.clone();
        let mut again = lifecycle.clone();
        again.data[0] = 40;
        loop {
            let txc = u16::from_le_bytes(padded[5].1.data[TX_COUNT_OFF..TX_COUNT_OFF + 2].try_into().unwrap());
            if txc as u64 > CAP_CAPPED_T192 { break; }
            let r = exec(&m, &again, &padded);
            assert!(r.raw_result.is_ok(), "cap pad: {:?}", r.raw_result);
            for (k, acc) in padded.iter_mut() {
                if let Some(updated) = r.get_account(k) { *acc = updated.clone(); }
            }
        }
        let r = exec(&m, &lifecycle, &padded);
        assert!(r.raw_result.is_ok(), "cap pad payout: {:?}", r.raw_result);
        let txc = u16::from_le_bytes(r.return_data[0..2].try_into().unwrap());
        let k = u64::from_le_bytes(r.return_data[2..10].try_into().unwrap());
        assert!(txc as u64 > CAP_CAPPED_T192, "cap pad did not pass the cap: {txc}");
        let rent33 = m.sysvars.rent.minimum_balance(33);
        let short = rent33 - padded[8].1.lamports;
        assert_eq!(k, short + 5_000 * CAP_CAPPED_T192, "cap pad raised K");
    }
    let pool_before = accounts[0].1.lamports;
    let tracked_before = rd_u64(&accounts[0].1.data, 92);
    let recipient_before = accounts[9].1.lamports;
    let float_before = accounts[11].1.lamports;
    let payer_before_k = accounts[1].1.lamports;
    let nf_before = accounts[8].1.lamports;
    let count_before = rd_u32(&accounts[12].1.data, 4);
    let head_before = rd_u32(&accounts[12].1.data, 8);
    let pay_ix = prepared(&lifecycle);
    let pay_r = m.process_instruction(&pay_ix, &accounts);
    println!("LIFECYCLE payout: {:?} CU {} heap 262144", pay_r.raw_result, pay_r.compute_units_consumed);
    assert!(pay_r.raw_result.is_ok(), "lifecycle payout: {:?}", pay_r.raw_result);
    pause_shadow(&m, &accounts, &pay_ix, &pay_r, "payout");
    for (k, acc) in accounts.iter_mut() {
        if let Some(updated) = pay_r.get_account(k) { *acc = updated.clone(); }
    }
    let payout_cu = pay_r.compute_units_consumed;
    cu.push(payout_cu);
    assert_eq!(pay_r.return_data.len(), 10, "payout return data");
    let txc = u16::from_le_bytes(pay_r.return_data[0..2].try_into().unwrap());
    let k = u64::from_le_bytes(pay_r.return_data[2..10].try_into().unwrap());
    let rent33 = m.sysvars.rent.minimum_balance(33);
    let short = rent33 - nf_before;
    // Kept chain only. unchanged() checks a resend and then continues from the pre-resend
    // snapshot, so those landed resends are not parents of this payout. Birth writes 2
    // (stake tx + birth tx), then one increment per later kept transaction, including payout.
    assert_eq!(txc, 71, "payout tx count"); // P1b: 5 seals + 42 capped queries replace 42 x (uploads + op 23)
    // G12: K also prepays the payer's one signature on its own close (op 42).
    assert_eq!(k, short + 5_000 * u64::from(txc + 1).min(CAP_CAPPED_T192), "lifecycle g12 close K");
    assert_eq!(u16::from_le_bytes(accounts[5].1.data[TX_COUNT_OFF..TX_COUNT_OFF + 2].try_into().unwrap()), txc);
    unchanged(&m, &accounts, &lifecycle, "payout");
    assert_eq!(accounts[0].1.lamports, pool_before - pub_amount);
    assert_eq!(rd_u64(&accounts[0].1.data, 92), tracked_before - pub_amount, "exit debits tracked");
    assert_eq!(accounts[9].1.lamports, recipient_before + pub_amount - k - 100_000, "lifecycle contrib missing");
    assert_eq!(accounts[1].1.lamports, payer_before_k - short + k, "lifecycle payer K");
    assert_eq!(accounts[8].1.lamports, rent33, "nullifier rent");
    let moved = (accounts[0].1.lamports as i128 - pool_before as i128)
        + (accounts[9].1.lamports as i128 - recipient_before as i128)
        + (accounts[1].1.lamports as i128 - payer_before_k as i128)
        + (accounts[11].1.lamports as i128 - float_before as i128)
        + (accounts[8].1.lamports as i128 - nf_before as i128);
    assert_eq!(moved, 0, "payout lamports did not balance");
    assert_eq!(accounts[11].1.lamports, float_before + 100_000, "lifecycle contrib missing");
    assert_eq!(rd_u64(&accounts[11].1.data, 17), 100_000, "lifecycle contrib counter missing");
    assert_eq!(&accounts[0].1.data[48..84], &c_out[..], "exit payout must record C_out");
    assert_eq!(rd_u32(&accounts[12].1.data, 4), count_before + 1, "notetree next_index incremented on payout");
    assert_eq!(rd_u64(&accounts[0].1.data, 84), (count_before + 1) as u64, "pool crowd counter incremented on payout");
    assert_eq!(rd_u32(&accounts[12].1.data, 8), (head_before + 1) % (ROOT_RING_LEN as u32), "ring_head advanced on payout");
    // Verify the previous root is STILL in the ring, and the new root is at ring_head
    let new_head = rd_u32(&accounts[12].1.data, 8) as usize;
    assert_eq!(&accounts[12].1.data[RING_OFF + new_head * 36..RING_OFF + (new_head + 1) * 36], &accounts[0].1.data[4..40]);
    assert_eq!(&accounts[12].1.data[RING_OFF + (head_before as usize) * 36..RING_OFF + (head_before as usize + 1) * 36], &root[..]);
    assert_bucket_counters_stay_zero(&accounts[12].1.data);

    // A paid session past the deadline is swept by anyone. The nullifier comes from the session, not the caller:
    // a wrong hash does nothing. The stake goes back to the payer and the spent nullifier stays.
    {
        let stake_lam = accounts[7].1.lamports;
        let payer_before = accounts[1].1.lamports;
        let nf = accounts[8].1.data.clone();
        m.sysvars.clock.slot = 100 + 9_001;
        let mut wrong = lifecycle.clone();
        wrong.data[0] = 45;
        wrong.accounts[1].is_signer = false;
        wrong.data[33] ^= 1;
        let key = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &wrong.data[33..65]], &program()).0;
        let mut bad = accounts.clone();
        bad.push((key, Account::default()));
        wrong.accounts[8].pubkey = key;
        let r = m.process_instruction(&wrong, &bad);
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(186))", "lifecycle reclaim trusts caller nullifier");
        let mut paid = accounts.clone();
        let mut rec = lifecycle.clone();
        rec.data[0] = 45;
        rec.accounts[1].is_signer = false;
        invoke(&m, &mut paid, &rec, "reclaim-paid");
        assert_eq!(paid[1].1.lamports, payer_before + stake_lam, "lifecycle paid reclaim stake missing");
        assert_eq!(paid[8].1.data, nf, "paid reclaim closed the spent nullifier");
        assert!(paid[5].1.data.is_empty(), "paid session was not swept");
        m.sysvars.clock.slot = 100;
    }

    // A session whose note was paid by someone else closes at once. The tombstone stays, and the stake comes home.
    {
        let mut foreign = accounts.clone();
        foreign[8].1.data[1] ^= 1;
        let stake_lam = foreign[7].1.lamports;
        let payer_before = foreign[1].1.lamports;
        let mut ix = lifecycle.clone();
        ix.data[0] = 42;
        invoke(&m, &mut foreign, &ix, "lost-race close missing");
        assert!(foreign[5].1.data.is_empty(), "lifecycle lost-race close missing");
        assert_eq!(foreign[8].1.data[0], 2, "lifecycle lost-race close missing");
        assert_eq!(foreign[1].1.lamports, payer_before + stake_lam, "lifecycle lost-race close missing");
    }

    // Op 45, before the timeout: a nullifier already bound to someone else returns this payer's stake.
    {
        let stake_lam = ready[7].1.lamports;
        let payer_before = ready[1].1.lamports;
        let mut ix = lifecycle.clone();
        ix.data[0] = 45;
        ix.accounts[1].is_signer = false;
        for status in [2u8, 1u8] {
            let mut raced = ready.clone();
            raced[8].1.owner = program();
            raced[8].1.data = vec![status; 33];
            raced[8].1.data[1] ^= 1;
            let nf = raced[8].1.data.clone();
            invoke(&m, &mut raced, &ix, "lost-race reclaim missing");
            assert!(raced[5].1.data.is_empty(), "lifecycle lost-race reclaim missing");
            assert_eq!(raced[8].1.data, nf, "lifecycle lost-race reclaim missing");
            assert_eq!(raced[1].1.lamports, payer_before + stake_lam, "lifecycle lost-race reclaim missing");
        }
        // r3 D1: the unpayable bit (injected: op 41 sets it only on a finalized session) is not the born-late bit,
        // so a lost race still returns the stake.
        {
            let mut raced = ready.clone();
            raced[5].1.data[LATE_ATTACH_OFF] = 2;
            raced[8].1.owner = program();
            raced[8].1.data = vec![2u8; 33];
            raced[8].1.data[1] ^= 1;
            invoke(&m, &mut raced, &ix, "d1 lost race after record");
            assert_eq!(raced[1].1.lamports, payer_before + stake_lam, "lifecycle d1 lost race after record");
        }
    }

    // G14 and G17: "late" is decided by when the session was born, not when it attached.
    // A session born after the note was paid (G14 copier) forfeits its stake on a lost race.
    // A session born before the payout gets it back, whether it attached before the payout (honest loser),
    // after it (G17 owner), or never (G17 owner still in setup).
    {
        assert_eq!(m.sysvars.clock.slot, 100, "g14 runs before the deadline");
        let other = Pubkey::new_from_array([0x5Au8; 32]);
        let paid_tomb = Account {
            lamports: m.sysvars.rent.minimum_balance(33),
            data: { let mut d = vec![2u8; 33]; d[1..33].copy_from_slice(other.as_ref()); d },
            owner: program(),
            executable: false,
            rent_epoch: u64::MAX,
        };
        // r3 D3: the tombstone exists before birth, so op 43 refuses the session (guard 93). The stake is created in
        // the same transaction, so it rolls back with it and the payer loses one fee.
        // The born-late state below is then injected (no op reaches it now), so the late-flag rules stay pinned.
        let mut late = fresh.clone();
        for r in [5usize, 3, 0, 1, 2] {
            let ix = create(r, pre(r));
            for step in 0..sizes[r].div_ceil(10240) {
                if r == 3 && step == 0 {
                    let mut paid = subset(&late, &ix);
                    let at = paid.iter().position(|(k, _)| *k == late[8].0).expect("birth passes the nullifier");
                    paid[at].1 = paid_tomb.clone();
                    control(&m, &paid, &ix, 93);
                    let stake_ix = create(5, pre(5));
                    let stake_ix_key = fresh[7].0;
                    let mut tx_accounts = fresh.clone();
                    tx_accounts[8].1 = paid_tomb.clone();
                    let tx = exec_tx(&m, &[stake_ix, ix.clone()], &tx_accounts);
                    assert_eq!(format!("{:?}", tx.raw_result), "Err(InstructionError(1, Custom(193)))", "lifecycle d3 born-paid transaction");
                    let stake_key = stake_ix_key;
                    assert!(tx.get_account(&stake_key).map_or(true, |a| a.data.is_empty() && a.owner == Pubkey::default()), "lifecycle d3 born-paid kept the stake");
                    // A reserved (status 1) or foreign tombstone is not a paid note: birth goes on.
                    let mut reserved = subset(&late, &ix);
                    reserved[at].1 = paid_tomb.clone();
                    reserved[at].1.data[0] = 1;
                    let r1 = exec(&m, &ix, &reserved);
                    assert!(r1.raw_result.is_ok(), "lifecycle d3 status-1 birth: {:?}", r1.raw_result);
                }
                let mut sub = subset(&late, &ix);
                invoke(&m, &mut sub, &ix, &format!("g14 born-late create-{r}-{step}"));
                merge(&mut late, sub);
                if r == 3 && step == 0 {
                    assert_eq!(late[5].1.data[128], 0, "lifecycle d3 birth wrote late");
                    late[5].1.data[128] = 1;
                }
            }
        }
        late[8].1 = paid_tomb.clone();
        for (i, chunk) in input.chunks(3600).enumerate() {
            let ix = upload(0, i * 3600, chunk);
            let mut sub = subset(&late, &ix);
            invoke(&m, &mut sub, &ix, &format!("g14 born-late upload-{i}"));
            merge(&mut late, sub);
        }
        for stage in 0..8 {
            invoke(&m, &mut late, &setup_ix(stage, payer, true), &format!("g14 born-late setup-{stage}"));
        }
        let late_unattached = late.clone();
        invoke(&m, &mut late, &g14_attach, "g14 late attach");
        assert_eq!(late[5].1.data[META_OFF], 1, "lifecycle g14 late attach refused");
        assert_eq!(late[5].1.data[LATE_ATTACH_OFF], 1, "lifecycle g14 born-late flag");
        // G17: the owner was born before the payout. The copier pays while the owner is still in setup.
        let mut owner = g14_pre.clone();
        owner[8].1 = paid_tomb.clone();
        let owner_unattached = owner.clone();
        invoke(&m, &mut owner, &g14_attach, "g17 owner attach after payout");
        assert_eq!(owner[5].1.data[META_OFF], 1, "lifecycle g17 owner attach refused");
        assert_eq!(owner[5].1.data[LATE_ATTACH_OFF], 0, "lifecycle g17 owner marked late");
        let mut honest = g14_pre.clone();
        invoke(&m, &mut honest, &g14_attach, "g14 honest attach");
        honest[8].1 = paid_tomb.clone();
        for op in [45u8, 42u8] {
            let mut ix = g14_attach.clone();
            ix.data[0] = op;
            if op == 45 {
                ix.accounts[1].is_signer = false;
            }
            let mut r = late.clone();
            let stake_lam = r[7].1.lamports;
            assert!(stake_lam > 0, "g14 stake missing");
            let payer_before = r[1].1.lamports;
            let float_before = r[11].1.lamports;
            let held: u64 = r[2..8].iter().map(|(_, a)| a.lamports).sum();
            invoke(&m, &mut r, &ix, &format!("g14 late op {op}"));
            assert_eq!(r[1].1.lamports, payer_before, "lifecycle g14 late attach stake op {op}");
            assert_eq!(r[11].1.lamports, float_before + held, "lifecycle g14 late attach float op {op}");
            assert_eq!(r[8].1, paid_tomb, "lifecycle g14 late attach tombstone op {op}");
            assert!(r[5].1.data.is_empty(), "lifecycle g14 late attach session op {op}");
            assert_eq!((rd_u64(&r[11].1.data, 1), rd_u64(&r[11].1.data, 9)), (0, 0), "lifecycle g14 counters op {op}");
            println!("G14 op={op} born_late_forfeit={stake_lam} float_gain={held}");
            for (name, start) in [("honest loser", &honest), ("g17 owner", &owner)] {
                let mut h = start.clone();
                let stake_h = h[7].1.lamports;
                let payer_before_h = h[1].1.lamports;
                let float_before_h = h[11].1.lamports;
                let held_h: u64 = h[2..8].iter().map(|(_, a)| a.lamports).sum();
                invoke(&m, &mut h, &ix, &format!("{name} op {op}"));
                let tag = if name == "honest loser" { "g14 honest loser" } else { "g17 owner" };
                assert_eq!(h[1].1.lamports, payer_before_h + stake_h, "lifecycle {tag} stake op {op}");
                assert_eq!(h[11].1.lamports, float_before_h + held_h - stake_h, "lifecycle {tag} float op {op}");
                assert_eq!(h[8].1, paid_tomb, "lifecycle {tag} tombstone op {op}");
                assert!(h[5].1.data.is_empty(), "lifecycle {tag} session op {op}");
                assert_eq!((rd_u64(&h[11].1.data, 1), rd_u64(&h[11].1.data, 9)), (0, 0), "lifecycle {tag} counters op {op}");
                println!("LOST-RACE {tag} op={op} stake_back={stake_h} float_gain={}", held_h - stake_h);
            }
        }
        // G18: a session with no input declares a pending note at birth, and that note is then paid elsewhere.
        // It lost no race: anyone's op 45 before the deadline is refused, and the payer's own reclaim forfeits the stake.
        {
            let mut ni = fresh.clone();
            assert!(ni[8].1.data.is_empty(), "g18 note already paid at birth");
            for r in [5usize, 3, 0, 1, 2] {
                let ix = create(r, pre(r));
                for step in 0..sizes[r].div_ceil(10240) {
                    let mut sub = subset(&ni, &ix);
                    invoke(&m, &mut sub, &ix, &format!("g18 no-input create-{r}-{step}"));
                    merge(&mut ni, sub);
                }
            }
            assert_eq!((ni[5].1.data.len(), ni[5].1.data[META_OFF], ni[5].1.data[LATE_ATTACH_OFF]), (SESSION_BYTES, 0, 0), "g18 no-input session");
            assert!(ni[2].1.data.iter().all(|&b| b == 0), "g18 session has an input");
            ni[8].1 = paid_tomb.clone();
            let mut ix = g14_attach.clone();
            ix.data[0] = 45;
            ix.accounts[1].is_signer = false;
            let r = exec(&m, &ix, &ni);
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(181))", "lifecycle g18 no-input early refund");
            let payer_before = ni[1].1.lamports;
            let float_before = ni[11].1.lamports;
            let held: u64 = ni[2..8].iter().map(|(_, a)| a.lamports).sum();
            ix.accounts[1].is_signer = true;
            invoke(&m, &mut ni, &ix, "g18 no-input payer op 45");
            assert_eq!(ni[1].1.lamports, payer_before, "lifecycle g18 no-input stake");
            assert_eq!(ni[11].1.lamports, float_before + held, "lifecycle g18 no-input float");
            assert_eq!(ni[8].1, paid_tomb, "lifecycle g18 no-input tombstone");
            assert_eq!((rd_u64(&ni[11].1.data, 1), rd_u64(&ni[11].1.data, 9)), (0, 0), "lifecycle g18 no-input counters");
            println!("G18 no-input op=45 forfeit float_gain={held}");
        }
        // G17 owner still in setup when the copier pays: unattached, it lost no race either (G18), so anyone's op 45
        // before the deadline is refused. The owner attaches after the payout (born before it, so not late), and then
        // anyone's op 45 returns the stake.
        {
            let mut u = owner_unattached.clone();
            assert_eq!(u[5].1.data[META_OFF], 0, "g17 unattached owner must be unattached");
            let mut ix = g14_attach.clone();
            ix.data[0] = 45;
            ix.accounts[1].is_signer = false;
            let r = exec(&m, &ix, &u);
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(181))", "lifecycle g18 unattached owner early refund");
            invoke(&m, &mut u, &g14_attach, "g17 owner attach then reclaim");
            assert_eq!((u[5].1.data[META_OFF], u[5].1.data[LATE_ATTACH_OFF]), (1, 0), "lifecycle g17 owner attach after payout");
            let stake_u = u[7].1.lamports;
            let payer_before = u[1].1.lamports;
            let float_before = u[11].1.lamports;
            let held: u64 = u[2..8].iter().map(|(_, a)| a.lamports).sum();
            invoke(&m, &mut u, &ix, "g17 owner attached op 45");
            assert_eq!(u[1].1.lamports, payer_before + stake_u, "lifecycle g17 owner attach then reclaim stake");
            assert_eq!(u[11].1.lamports, float_before + held - stake_u, "lifecycle g17 owner attach then reclaim float");
            assert_eq!(u[8].1, paid_tomb, "lifecycle g17 owner attach then reclaim tombstone");
            assert!(u[5].1.data.is_empty(), "lifecycle g17 owner attach then reclaim session");
            assert_eq!((rd_u64(&u[11].1.data, 1), rd_u64(&u[11].1.data, 9)), (0, 0), "lifecycle g17 owner attach then reclaim counters");
            println!("G17 owner attach-after-payout op=45 stake_back={stake_u} float_gain={}", held - stake_u);
        }
        // G19: past the deadline, an op 45 for the unattached owner with any other hash (and a[8] matching that hash)
        // is refused, so it cannot forfeit a session whose declared note was paid. With the declared hash it is a
        // plain timeout: the owner did not attach, so the stake goes to the float.
        {
            m.sysvars.clock.slot = 100 + 9_001;
            let mut ix = g14_attach.clone();
            ix.data[0] = 45;
            ix.accounts[1].is_signer = false;
            let mut wrong = ix.clone();
            wrong.data[33] ^= 1;
            let key = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &wrong.data[33..65]], &program()).0;
            wrong.accounts[8].pubkey = key;
            let mut w = owner_unattached.clone();
            w.push((key, Account::default()));
            let r = exec(&m, &wrong, &w);
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(186))", "lifecycle g19 declared-paid wrong hash");
            let mut u = owner_unattached.clone();
            let payer_before = u[1].1.lamports;
            let float_before = u[11].1.lamports;
            let held: u64 = u[2..8].iter().map(|(_, a)| a.lamports).sum();
            invoke(&m, &mut u, &ix, "g18 unattached owner deadline op 45");
            assert_eq!(u[1].1.lamports, payer_before, "lifecycle g18 unattached owner deadline stake");
            assert_eq!(u[11].1.lamports, float_before + held, "lifecycle g18 unattached owner deadline float");
            m.sysvars.clock.slot = 100;
        }
        // G14, copier born late and never attached: unattached, so it lost no race (G18). Anyone's op 45 waits for
        // the deadline; the payer's own op 45 sweeps it now. Either way the stake goes to the float.
        {
            let mut u = late_unattached.clone();
            assert_eq!(u[5].1.data[META_OFF], 0, "g14 born-late copier must be unattached");
            let mut ix = g14_attach.clone();
            ix.data[0] = 45;
            ix.accounts[1].is_signer = false;
            let r = exec(&m, &ix, &u);
            assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(181))", "lifecycle g18 born-late unattached early");
            ix.accounts[1].is_signer = true;
            let payer_before = u[1].1.lamports;
            let float_before = u[11].1.lamports;
            let held: u64 = u[2..8].iter().map(|(_, a)| a.lamports).sum();
            invoke(&m, &mut u, &ix, "g14 born-late unattached op 45");
            assert_eq!(u[1].1.lamports, payer_before, "lifecycle g14 born-late unattached stake");
            assert_eq!(u[11].1.lamports, float_before + held, "lifecycle g14 born-late unattached float");
            assert_eq!(u[8].1, paid_tomb, "lifecycle g14 born-late unattached tombstone");
            assert_eq!((rd_u64(&u[11].1.data, 1), rd_u64(&u[11].1.data, 9)), (0, 0), "lifecycle g14 born-late unattached counters");
            println!("G14 born-late unattached op=45 forfeit float_gain={held}");
        }
    }

    // Double-spend rejection: a second session trying to reuse the SAME nullifier PDA is rejected with guard 24!
    {
        let mut dbl = ready.clone();
        dbl[8].1 = accounts[8].1.clone(); // paid nullifier from first spend
        // Use a different session PDA (e.g. payer_b's session) so nullifier[1..] != new_session
        let fake_sess = Pubkey::new_unique();
        dbl[8].1.data[1..33].copy_from_slice(fake_sess.as_ref());
        let mut fix = lifecycle.clone();
        fix.data[0] = 40;
        control(&m, &dbl, &fix, 24);
    }

    // G2 on an attached session: a paid nullifier of a different hash is not this session's close.
    {
        let mut ix = lifecycle.clone();
        ix.data[0] = 42;
        ix.data[33] ^= 1;
        let key = Pubkey::find_program_address(&[b"nullifier", pool.as_ref(), &ix.data[33..65]], &program()).0;
        ix.accounts[8].pubkey = key;
        let mut bad = ready.clone();
        bad[8].0 = key;
        bad[8].1.owner = program();
        bad[8].1.lamports = m.sysvars.rent.minimum_balance(33);
        bad[8].1.data = vec![2u8; 33];
        let session_key = bad[5].0;
        bad[8].1.data[1..33].copy_from_slice(session_key.as_ref());
        control(&m, &bad, &ix, 82);
    }

    // Close (op 42)
    lifecycle.data[0] = 42;
    for id in [6, 7, 8] {
        let mut bad = accounts.clone();
        match id {
            6 => bad[8].1.owner = Pubkey::new_unique(),
            7 => bad[8].1.data[0] = 1,
            8 => bad[5].1.owner = Pubkey::new_unique(),
            _ => unreachable!(),
        }
        control(&m, &bad, &lifecycle, id);
    }
    {
        let mut bad = accounts.clone();
        bad[11].1.owner = Pubkey::new_unique();
        control(&m, &bad, &lifecycle, 47);
    }
    {
        let mut donated = accounts.clone();
        donated[5].1.lamports += 1;
        invoke(&m, &mut donated, &lifecycle, "donation desync");
        assert_eq!(rd_u64(&donated[11].1.data, 1), 0, "lifecycle donation desync");
        assert_eq!(rd_u64(&donated[11].1.data, 9), 0, "lifecycle donation desync");
    }
    // G8: attach closed the input PDA. A System transfer into it must not stop close.
    {
        let mut donated = accounts.clone();
        assert!(donated[2].1.data.is_empty() && donated[2].1.owner == Pubkey::default(), "g8 input not closed by attach");
        let gift = m.sysvars.rent.minimum_balance(0);
        donated[2].1.lamports = gift;
        let stake_lam = donated[7].1.lamports;
        let payer_before = donated[1].1.lamports;
        invoke(&m, &mut donated, &lifecycle, "g8 donated close");
        assert_eq!(donated[2].1.lamports, gift, "lifecycle g8 close took the donation");
        assert!(donated[5].1.data.is_empty(), "lifecycle g8 close left the session");
        assert_eq!(donated[1].1.lamports, payer_before + stake_lam, "lifecycle g8 close stake");
        assert_eq!(rd_u64(&donated[11].1.data, 1), 0, "lifecycle g8 close counters");
        assert_eq!(rd_u64(&donated[11].1.data, 9), 0, "lifecycle g8 close counters");
        println!("G8_CLOSE gift={gift} stake={stake_lam} reserved=0 outstanding=0");
    }
    let float_close = accounts[11].1.lamports;
    cu.push(invoke(&m, &mut accounts, &lifecycle, "close"));
    unchanged(&m, &accounts, &lifecycle, "close");
    let permanent_rent = accounts[8].1.lamports;
    // The nullifier shortfall comes back inside K. What stays with the payer is 5,000 lamports
    // per counted signature plus one for this close, plus the stake close returns.
    assert_eq!(accounts[1].1.lamports, refund_before + stake + 5_000 * 72);
    assert_eq!(accounts[11].1.lamports, float_close + rent_total - stake);
    assert_eq!(accounts[11].1.lamports, float_start + 100_000, "lifecycle contrib missing");

    // ---- 6. LIVE chained spends (NO fixtures!): spend change note -> top-up -> private transfer ----
    let mut live_store: Vec<(Pubkey, Account)> = vec![
        (pool, accounts[0].1.clone()),
        (notetree_key, accounts[12].1.clone()),
        (config_key, config_acc.clone()),
        (float_key, accounts[11].1.clone()),
        (payer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
        (payer_b, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
        (accounts[8].0, accounts[8].1.clone()),
        system_acc.clone(),
    ];

    if Path::new("out/notetree-e2e/a-spend-change/cached/setup-input.bin").exists()
        && parent_dir.ends_with("a-exit")
    {
        // P3a hooks (DESIGN 3.5). Each row runs on a copy of the live store, so the chained flow is unchanged.
        let lam_of = |s: &[(Pubkey, Account)], k: Pubkey| s.iter().find(|(x, _)| *x == k).unwrap().1.lamports;
        let data_of = |s: &[(Pubkey, Account)], k: Pubkey| s.iter().find(|(x, _)| *x == k).unwrap().1.data.clone();
        let set_declared = |s: &[(Pubkey, Account)], ix: &Instruction, who: Pubkey| {
            let mut c = s.to_vec();
            let sess = ix.accounts[5].pubkey;
            c.iter_mut().find(|(k, _)| *k == sess).unwrap().1.data[META_OFF + 72..META_OFF + 104].copy_from_slice(who.as_ref());
            c
        };
        let at_fee = |s: &[(Pubkey, Account)], fee: u64| {
            let mut c = s.to_vec();
            wr_u64(&mut c.iter_mut().find(|(k, _)| *k == config_key).unwrap().1.data, 104, fee);
            c
        };
        let mut spend_change_hook = |op: u8, s: &[(Pubkey, Account)], ix: &Instruction| match op {
            // fee-only-bound: the proof names the payer, the session declares the float: G_DECLARE at attach.
            39 => control(&m, &subset(&set_declared(s, ix, float_key), ix), ix, 80),
            40 => unused_role_rows(&m, s, ix, "op40"),
            // exit-regression (relayed, as freeze 1): recipient amount - charged - K, payer K, float + charged.
            41 => {
                // reviewer F3 (session search reused): another of the payer's session PDAs in the session slot is check 5.
                let mut wrong = ix.clone();
                wrong.accounts[5].pubkey = ix.accounts[6].pubkey;
                control(&m, &subset(s, &wrong), &wrong, 5);
                unused_role_rows(&m, s, ix, "op41");
                let mut c = subset(s, ix);
                let recip = ix.accounts[9].pubkey;
                assert_ne!(recip, payer);
                let (p0, r0, f0, pool0) = (lam_of(&c, payer), lam_of(&c, recip), lam_of(&c, float_key), lam_of(&c, pool));
                let txc = rd_u16(&data_of(&c, ix.accounts[5].pubkey), TX_COUNT_OFF) as u64;
                invoke(&m, &mut c, ix, "p3a-exit-regression");
                // K = the 33-byte tombstone rent (it funds the nullifier) + 5,000 per signature: those counted
                // before, this payout, and the close. The payer receives the signature part.
                let k = 5_000 * (txc + 2).min(CAP_CAPPED_T192 as u64);
                let rent33 = m.sysvars.rent.minimum_balance(33);
                assert_eq!(lam_of(&c, payer), p0 + k, "lifecycle p3a exit-regression K");
                assert_eq!(lam_of(&c, recip), r0 + 300_000_000 - 100_000 - k - rent33, "lifecycle p3a exit-regression recipient");
                assert_eq!(lam_of(&c, float_key), f0 + 100_000, "lifecycle p3a exit-regression float");
                assert_eq!(lam_of(&c, pool), pool0 - 300_000_000, "lifecycle p3a exit-regression pool");
            }
            _ => {}
        };
        // V7-B2-I1: the pause-refused session (paused) and its op 45, reclaimed past the deadline by a non-signer after
        // 6c (the hooks hold `m` until then, so the clock cannot move earlier).
        let mut v7_late_reclaim_slot: Option<(Vec<(Pubkey, Account)>, Instruction)> = None;
        let v7_late_reclaim = &mut v7_late_reclaim_slot;
        let mut topup_hook = |op: u8, s: &[(Pubkey, Account)], ix: &Instruction| {
            if op != 41 {
                return;
            }
            let c0 = subset(s, ix);
            let (p0, pool0, f0) = (lam_of(&c0, payer_b), lam_of(&c0, pool), lam_of(&c0, float_key));
            let (t0, k0) = (rd_u64(&data_of(&c0, pool), 92), rd_u64(&data_of(&c0, float_key), 17));
            // topup-fee: payer -(p + charged), pool and tracked +p, float and contributions +charged.
            // The payer also funds the 33-byte nullifier tombstone created here, as before P3a.
            let rent33 = m.sysvars.rent.minimum_balance(33);
            // V7 B2 (reviewer review; coordinator 12-10: users must not pay for our pause): this top-up was born before
            // any pause. Paused, its op 41 lands, moves no lamports and records PAUSE_REFUSED_BIT; the record is final
            // (op 41 again, paused or unpaused, is 197); op 45 then returns the stake to the payer, paused or not. A
            // session reclaimed without that record (it never reached op 41) still forfeits. Unpaused, the rows below
            // pay the unflagged session as before.
            {
                let pz = v7_paused(&c0, 1);
                let mut fz = subset(&pz, ix);
                let lam0: Vec<u64> = fz.iter().map(|(_, a)| a.lamports).collect();
                invoke(&m, &mut fz, ix, "v7-paused-topup-payout");
                assert_eq!(fz.iter().map(|(_, a)| a.lamports).collect::<Vec<_>>(), lam0, "v7 paused top-up payout moved lamports");
                let sess = ix.accounts[5].pubkey;
                assert_eq!(data_of(&fz, sess)[LATE_ATTACH_OFF] & PAUSE_REFUSED_BIT, PAUSE_REFUSED_BIT, "v7 paused top-up payout records the bit");
                assert_eq!(lam_of(&fz, pool), pool0, "v7 paused top-up payout: pool unchanged");
                assert_eq!(rd_u64(&data_of(&fz, pool), 92), t0, "v7 paused top-up payout: tracked unchanged");
                // Final: no op 41 pays this session again, paused or unpaused.
                control(&m, &fz, ix, G_PAUSE_REFUSED);
                let fo = v7_paused(&fz, 0);
                control(&m, &fo, ix, G_PAUSE_REFUSED);
                let mut rec = ix.clone();
                rec.data[0] = 45;
                *v7_late_reclaim = Some((fz.clone(), rec.clone()));
                for (st, tag) in [(&fz, "paused"), (&fo, "unpaused")] {
                    let mut rz = subset(st, &rec);
                    let (stake, held): (u64, u64) = (lam_of(&rz, ix.accounts[7].pubkey), ix.accounts[2..8].iter().map(|k| lam_of(&rz, k.pubkey)).sum());
                    let (pp, fp) = (lam_of(&rz, payer_b), lam_of(&rz, float_key));
                    invoke(&m, &mut rz, &rec, &format!("v7-pause-refused-reclaim-{tag}"));
                    assert!(data_of(&rz, sess).is_empty(), "v7 pause-refused reclaim closes the session ({tag})");
                    assert_eq!(lam_of(&rz, pool), pool0, "v7 pause-refused reclaim: pool unchanged ({tag})");
                    assert_eq!((lam_of(&rz, payer_b), lam_of(&rz, float_key)), (pp + stake, fp + held - stake), "v7 pause-refused reclaim: stake {stake} back to the payer ({tag})");
                    println!("V7 PAUSED TOP-UP PAYOUT ({tag} reclaim): op 41 recorded the pause, moved nothing; then 197; op 45 returned the stake {stake} to the payer");
                }
                // Without the record (the session never reached op 41 while paused) the stake still goes to the float.
                let mut rz = subset(&pz, &rec);
                let held: u64 = ix.accounts[2..8].iter().map(|k| lam_of(&rz, k.pubkey)).sum();
                let (pp, fp) = (lam_of(&rz, payer_b), lam_of(&rz, float_key));
                invoke(&m, &mut rz, &rec, "v7-paused-unflagged-reclaim");
                assert_eq!((lam_of(&rz, payer_b), lam_of(&rz, float_key)), (pp, fp + held), "v7 unflagged paused reclaim forfeits as before");
            }
            let mut c = c0.clone();
            invoke(&m, &mut c, ix, "p3a-topup-fee");
            assert_eq!(lam_of(&c, payer_b), p0 - 200_000_000 - 100_000 - rent33, "lifecycle p3a topup-fee payer");
            assert_eq!(lam_of(&c, pool), pool0 + 200_000_000, "lifecycle p3a topup-fee pool");
            assert_eq!(rd_u64(&data_of(&c, pool), 92), t0 + 200_000_000, "lifecycle p3a topup-fee tracked");
            assert_eq!(lam_of(&c, float_key), f0 + 100_000, "lifecycle p3a topup-fee float");
            assert_eq!(rd_u64(&data_of(&c, float_key), 17), k0 + 100_000, "lifecycle p3a topup-fee contributions");
            // topup-fee-resend: a resent payout pays nothing twice.
            unchanged(&m, &c, ix, "p3a-topup-fee-resend");
            // V7-B2-L1 (reviewer B2 review): the top-up paid, then the pool paused, then op 41 is retried. It is the same
            // idempotent Ok as unpaused: nothing moves (`unchanged`: only the counted signature), no PAUSE_REFUSED_BIT;
            // again while paused, and again after the unpause.
            {
                let sess = ix.accounts[5].pubkey;
                let mut st = v7_paused(&c, 1);
                let lam0: Vec<u64> = st.iter().map(|(_, a)| a.lamports).collect();
                for tag in ["paused", "paused-again"] {
                    unchanged(&m, &st, ix, &format!("v7-paid-then-{tag}-retry"));
                    invoke(&m, &mut st, ix, &format!("v7-paid-then-{tag}-retry"));
                    assert_eq!(data_of(&st, sess)[LATE_ATTACH_OFF] & PAUSE_REFUSED_BIT, 0, "v7 paid-then-{tag} retry must not record the pause");
                    assert_eq!(st.iter().map(|(_, a)| a.lamports).collect::<Vec<_>>(), lam0, "v7 paid-then-{tag} retry moved lamports");
                }
                let mut st = v7_paused(&st, 0);
                unchanged(&m, &st, ix, "v7-paid-then-unpaused-retry");
                invoke(&m, &mut st, ix, "v7-paid-then-unpaused-retry");
                assert_eq!(data_of(&st, sess)[LATE_ATTACH_OFF] & PAUSE_REFUSED_BIT, 0, "v7 paid-then-unpaused retry: no record");
                assert_eq!(st.iter().map(|(_, a)| a.lamports).collect::<Vec<_>>(), lam0, "v7 paid-then-unpaused retry moved lamports");
                // The exception is only for this session's own payment: a nullifier that another session paid
                // (status 2, naming that one) is still recorded while paused (unpaused it is check 24).
                let mut other = c.clone();
                other.iter_mut().find(|(k, _)| *k == ix.accounts[8].pubkey).unwrap().1.data[1..33].copy_from_slice(ix.accounts[6].pubkey.as_ref());
                control(&m, &other, ix, 24);
                let mut oz = v7_paused(&other, 1);
                let lam1: Vec<u64> = oz.iter().map(|(_, a)| a.lamports).collect();
                invoke(&m, &mut oz, ix, "v7-other-paid-paused");
                assert_eq!(data_of(&oz, sess)[LATE_ATTACH_OFF] & PAUSE_REFUSED_BIT, PAUSE_REFUSED_BIT, "v7 other-paid paused op 41 records the pause");
                assert_eq!(oz.iter().map(|(_, a)| a.lamports).collect::<Vec<_>>(), lam1, "v7 other-paid paused op 41 moved lamports");
                // And only for status 2: a tombstone of this session still at status 1 (unpaid; a payout creates and
                // pays it in one instruction, so this state is synthetic) is recorded while paused.
                let mut unpaid = c.clone();
                unpaid.iter_mut().find(|(k, _)| *k == ix.accounts[8].pubkey).unwrap().1.data[0] = 1;
                let mut uz = v7_paused(&unpaid, 1);
                let lam2: Vec<u64> = uz.iter().map(|(_, a)| a.lamports).collect();
                invoke(&m, &mut uz, ix, "v7-status1-paused");
                assert_eq!(data_of(&uz, sess)[LATE_ATTACH_OFF] & PAUSE_REFUSED_BIT, PAUSE_REFUSED_BIT, "v7 status-1 paused op 41 records the pause");
                assert_eq!(uz.iter().map(|(_, a)| a.lamports).collect::<Vec<_>>(), lam2, "v7 status-1 paused op 41 moved lamports");
                // V7 round 2 (reviewer B2 review, LOW): the exception also needs a[8] owned by this program and exactly 33
                // bytes. Each row keeps the paid bytes (status 2, this session) at the canonical address and breaks one
                // of the two; paused, op 41 must still record the pause and move nothing.
                // - foreign owner, same 33 paid bytes: without the owner check this would take the paid Ok (no record).
                // - program-owned, 0 bytes: without the length check op 41 would read n[0] of an empty account and fail.
                // - program-owned, 34 bytes (paid bytes + 1): recorded. Not a kill row for the length check alone (the
                //   session compare of n[1..] already fails at 33 bytes), kept as the long-side control.
                let nf_key = ix.accounts[8].pubkey;
                let variants: [(&str, fn(&mut Account)); 3] = [
                    ("foreign-owner", |a| a.owner = Pubkey::new_unique()),
                    ("empty", |a| a.data.clear()),
                    ("34-bytes", |a| a.data.push(0)),
                ];
                for (tag, f) in variants {
                    let mut bad = c.clone();
                    f(&mut bad.iter_mut().find(|(k, _)| *k == nf_key).unwrap().1);
                    let mut bz = v7_paused(&bad, 1);
                    let lam3: Vec<u64> = bz.iter().map(|(_, a)| a.lamports).collect();
                    invoke(&m, &mut bz, ix, &format!("v7-paid-looking-{tag}-paused"));
                    assert_eq!(data_of(&bz, sess)[LATE_ATTACH_OFF] & PAUSE_REFUSED_BIT, PAUSE_REFUSED_BIT, "v7 paid-looking {tag} paused op 41 records the pause");
                    assert_eq!(bz.iter().map(|(_, a)| a.lamports).collect::<Vec<_>>(), lam3, "v7 paid-looking {tag} paused op 41 moved lamports");
                }
                println!("V7 R2 (reviewer B2 LOW): paid-looking nullifier with a foreign owner, 0 bytes or 34 bytes: paused op 41 records the pause, nothing moved");
                println!("V7-B2-L1: paid top-up retried paused (twice) and unpaused: Ok, nothing moved, no pause record; other-paid and status-1 nullifiers still recorded");
            }
            // fee-snapshot: governance moves contrib after birth; the payout charges the birth value.
            for fee in [0u64, 1, u64::MAX] {
                let mut c = at_fee(&c0, fee);
                invoke(&m, &mut c, ix, "p3a-fee-snapshot-topup");
                assert_eq!(lam_of(&c, float_key), f0 + 100_000, "lifecycle p3a fee-snapshot topup {fee}");
                assert_eq!(lam_of(&c, payer_b), p0 - 200_000_000 - 100_000 - rent33, "lifecycle p3a fee-snapshot topup {fee}");
            }
        };
        // payable-recheck: attach and ops 40/41 re-check amount >= the birth fee (session copy at META_OFF + 160).
        let fee_above = |s: &[(Pubkey, Account)], ix: &Instruction| {
            let mut c = subset(s, ix);
            let sess = ix.accounts[5].pubkey;
            wr_u64(&mut c.iter_mut().find(|(k, _)| *k == sess).unwrap().1.data, META_OFF + 160, 100_001);
            c
        };
        let mut fee_only_hook = |op: u8, s: &[(Pubkey, Account)], ix: &Instruction| match op {
            // fee-only-bound: the proof names the float, the session declares the payer: G_DECLARE at attach.
            39 => {
                // P3b: exactly the fee is a direct fee-only spend, not born capped.
                assert_eq!(session_mode(s, &ix.accounts[5].pubkey), 0, "lifecycle p3b fee-only direct mode");
                control(&m, &subset(&set_declared(s, ix, payer), ix), ix, 80);
                control(&m, &fee_above(s, ix), ix, 74);
            }
            // fee-only-account-40 / -41 (and fee-only-owned): a[9] must be the float, at each op on its own.
            40 | 41 => {
                control(&m, &fee_above(s, ix), ix, 74);
                assert_eq!(ix.accounts[9].pubkey, float_key);
                for bad in [payer, config_key, pool, notetree_key, payer_b] {
                    let mut bx = ix.clone();
                    bx.accounts[9] = AccountMeta::new(bad, false);
                    let mut c = subset(s, &bx);
                    if !c.iter().any(|(k, _)| *k == bad) {
                        c.push((bad, acct(vec![], Pubkey::default())));
                    }
                    control(&m, &c, &bx, 90);
                }
                if op == 41 {
                    let c0 = subset(s, ix);
                    let (p0, pool0, f0) = (lam_of(&c0, payer), lam_of(&c0, pool), lam_of(&c0, float_key));
                    // r3 D1 fee-only: the float is this program's account and also the payee, so it is not an
                    // unpayable recipient. A finalized fee-only session that its payer abandons forfeits the stake.
                    {
                        assert_eq!(data_of(&c0, ix.accounts[5].pubkey)[META_OFF + 159], 1, "d1 fee-only must be finalized");
                        let stake = lam_of(&c0, ix.accounts[7].pubkey);
                        assert!(stake > 0, "d1 fee-only stake missing");
                        let mut rx = ix.clone();
                        rx.data[0] = 45;
                        let mut c = c0.clone();
                        invoke(&m, &mut c, &rx, "d1 fee-only reclaim");
                        assert_eq!(lam_of(&c, payer), p0, "lifecycle d1 fee-only forfeit");
                        assert!(lam_of(&c, float_key) >= f0 + stake, "lifecycle d1 fee-only forfeit");
                    }
                    let (t0, k0) = (rd_u64(&data_of(&c0, pool), 92), rd_u64(&data_of(&c0, float_key), 17));
                    let txc = rd_u16(&data_of(&c0, ix.accounts[5].pubkey), TX_COUNT_OFF);
                    assert!(txc > 0, "fee-only-direct needs txc > 0");
                    // fee-only-direct + fee-only-alias: payer 0, float exactly +charged (credited once, through a[11]).
                    let mut c = c0.clone();
                    invoke(&m, &mut c, ix, "p3a-fee-only-direct");
                    assert_eq!(data_of(&c, ix.accounts[5].pubkey)[LATE_ATTACH_OFF], 0, "lifecycle d1 fee-only recorded unpayable");
                    // No K on a direct fee-only payout; the payer funds the 33-byte tombstone, as on every direct payout.
                    assert_eq!(lam_of(&c, payer), p0 - m.sysvars.rent.minimum_balance(33), "lifecycle p3a fee-only-direct payer");
                    assert_eq!(lam_of(&c, float_key), f0 + 100_000, "lifecycle p3a fee-only-alias");
                    assert_eq!(lam_of(&c, pool), pool0 - 100_000, "lifecycle p3a fee-only-direct pool");
                    assert_eq!(rd_u64(&data_of(&c, pool), 92), t0 - 100_000, "lifecycle p3a fee-only-direct tracked");
                    assert_eq!(rd_u64(&data_of(&c, float_key), 17), k0 + 100_000, "lifecycle p3a fee-only-direct contributions");
                    let sum = |s: &[(Pubkey, Account)]| s.iter().map(|(_, a)| a.lamports as u128).sum::<u128>();
                    assert_eq!(sum(&c), sum(&c0), "lifecycle p3a fee-only-alias conserved");
                    for fee in [0u64, u64::MAX] {
                        let mut c = at_fee(&c0, fee);
                        invoke(&m, &mut c, ix, "p3a-fee-snapshot-fee-only");
                        assert_eq!(lam_of(&c, float_key), f0 + 100_000, "lifecycle p3a fee-snapshot fee-only {fee}");
                    }
                }
            }
            // payout-resend-no-fee: ops 39, 40 and 41 resent after a lost response change nothing (no second fee or K).
            139 | 140 | 141 => unchanged(&m, &subset(s, ix), ix, &format!("p3a-payout-resend-no-fee-{}", op - 100)),
            _ => {}
        };

        // 6a. User A spends the change note C_A_change (index 2, 0.5 SOL -> exits 0.3 SOL, keeps 0.2 SOL)
        let pool_lam_before = live_store[0].1.lamports;
        let tracked_before = rd_u64(&live_store[0].1.data, 92);
        let (p2_cu, q2_max, b2) = run_live_spend(
            &m, &mut live_store, pool, notetree_key, config_key, float_key, system,
            payer, "out/notetree-e2e/a-spend-change/cached", "out/notetree-e2e/a-spend-change/full",
            42, "spend-change", false, &mut spend_change_hook,
        );
        max = max.max(q2_max);
        assert_eq!(b2.pub_amount, 300_000_000);
        assert_eq!(live_store[0].1.lamports, pool_lam_before - 300_000_000, "spend-change must debit pool by 0.3 SOL");
        assert_eq!(rd_u64(&live_store[0].1.data, 92), tracked_before - 300_000_000, "spend-change debits tracked");
        assert_eq!(rd_u32(&live_store[1].1.data, 4), 4, "crowd counter == 4 after spend-change");
        assert_eq!(rd_u64(&live_store[0].1.data, 84), 4);
        assert_eq!(live_store[3].1.lamports, float_start + 200_000, "lifecycle contrib missing");
        let _ = p2_cu;

        // 6b. User B public top-up (+0.2 SOL into C_B at index 1 -> 1.0 SOL note at index 4) + cap guard test
        let contrib0 = rd_u64(&live_store[3].1.data, 17);
        let pool_lam_before = live_store[0].1.lamports;
        let tracked_before = rd_u64(&live_store[0].1.data, 92);
        let (_, q3_max, b3) = run_live_spend(
            &m, &mut live_store, pool, notetree_key, config_key, float_key, system,
            payer_b, "out/notetree-e2e/t192-topup/cached", "out/notetree-e2e/t192-topup/full",
            42, "live-topup", true, &mut topup_hook,
        );
        max = max.max(q3_max);
        assert_eq!(b3.pub_sign, 1);
        assert_eq!(b3.pub_amount, 200_000_000);
        assert_eq!(live_store[0].1.lamports, pool_lam_before + 200_000_000, "top-up must credit pool by +0.2 SOL");
        assert_eq!(rd_u64(&live_store[0].1.data, 92), tracked_before + 200_000_000, "top-up credits tracked");
        // P3a topup-fee: a top-up pays the Config fee once, by System transfer from the payer.
        assert_eq!(live_store[3].1.lamports, float_start + 300_000, "lifecycle p3a topup-fee");
        assert_eq!(rd_u64(&live_store[3].1.data, 17), contrib0 + 100_000, "lifecycle p3a topup-fee");
        assert_eq!(rd_u32(&live_store[1].1.data, 4), 5, "crowd counter == 5 after live top-up");
        assert_eq!(rd_u64(&live_store[0].1.data, 84), 5);

        // P3b: relayed fee-only on copies of the live store (same note as 6c, never merged). The relayer is the
        // session payer. K is computed independently: the tombstone rent plus 5,000 per signature (counted, this
        // payout, the close), capped at 96; the relayer gets min(K, amount - fee), the float the fee + the rest.
        for (dir, amt) in [("fee-only-relayed", 1_700_560u64), ("fee-only-clamp", 600_000u64)] {
            // r16: the fixture proof binds amount 1,700,560 = fee + kmax at 6,960 x 1.0. At a lower rent that amount
            // exceeds fee + kmax and birth refuses it (guard 91, covered at every rent by the fee-only-range rows).
            let kmax_now = m.sysvars.rent.minimum_balance(33) + 5_000 * CAP_CAPPED_T192;
            if amt > 100_000 + kmax_now {
                println!("P3B fee-only {dir}: SKIPPED at this rent, fixture amount {amt} > fee + kmax {} (guard 91 at birth)", 100_000 + kmax_now);
                continue;
            }
            let mut s = live_store.clone();
            let relayer = Pubkey::new_from_array([0x5d; 32]);
            s.push((relayer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }));
            let mut relayed_hook = |op: u8, st: &[(Pubkey, Account)], ix: &Instruction| match op {
                39 => assert_eq!(session_mode(st, &ix.accounts[5].pubkey), 2, "lifecycle p3b fee-only born capped"),
                40 | 41 => {
                    for bad in [relayer, config_key, pool] {
                        let mut bx = ix.clone();
                        bx.accounts[9] = AccountMeta::new(bad, false);
                        control(&m, &subset(st, &bx), &bx, 90);
                    }
                    if op == 41 {
                        let c0 = subset(st, ix);
                        let txc = rd_u16(&data_of(&c0, ix.accounts[5].pubkey), TX_COUNT_OFF) as u64;
                        let rent33 = m.sysvars.rent.minimum_balance(33);
                        let k = rent33 + 5_000 * (txc + 2).min(CAP_CAPPED_T192 as u64);
                        let to_payer = k.min(amt - 100_000);
                        let leftover = amt - 100_000 - to_payer;
                        let (p0, f0, pool0) = (lam_of(&c0, relayer), lam_of(&c0, float_key), lam_of(&c0, pool));
                        let k0 = rd_u64(&data_of(&c0, float_key), 17);
                        let mut c = c0.clone();
                        invoke(&m, &mut c, ix, &format!("p3b-{dir}"));
                        // fee-only-k-clamp / fee-only-leftover: the relayer also funded the tombstone in this op.
                        assert_eq!(lam_of(&c, relayer) as i128, p0 as i128 + to_payer as i128 - rent33 as i128, "lifecycle p3b {dir} relayer");
                        assert_eq!(lam_of(&c, float_key), f0 + 100_000 + leftover, "lifecycle p3b {dir} float");
                        assert_eq!(rd_u64(&data_of(&c, float_key), 17), k0 + 100_000 + leftover, "lifecycle p3b {dir} contributions");
                        assert_eq!(lam_of(&c, pool), pool0 - amt, "lifecycle p3b {dir} pool");
                        println!("P3B fee-only {dir}: amount={amt} txc={txc} K={k} to_relayer={to_payer} leftover={leftover}");
                        // r16 fee-only-leftover: where this rent allows K < amount - fee, a copy with the session's
                        // signature count set to 0 pays the relayer the whole K and the float the rest. Covers the
                        // leftover path the skipped fee-only-relayed fixture covers at 6,960 x 1.0.
                        let k1 = rent33 + 5_000 * 2;
                        if dir == "fee-only-clamp" && k1 < amt - 100_000 {
                            let mut c1 = c0.clone();
                            let sd = &mut c1.iter_mut().find(|(x, _)| *x == ix.accounts[5].pubkey).unwrap().1.data;
                            sd[TX_COUNT_OFF..TX_COUNT_OFF + 2].copy_from_slice(&0u16.to_le_bytes());
                            let left1 = amt - 100_000 - k1;
                            invoke(&m, &mut c1, ix, "p3b-fee-only-leftover");
                            assert_eq!(lam_of(&c1, relayer) as i128, p0 as i128 + k1 as i128 - rent33 as i128, "lifecycle r16 fee-only-leftover relayer");
                            assert_eq!(lam_of(&c1, float_key), f0 + 100_000 + left1, "lifecycle r16 fee-only-leftover float");
                            assert_eq!(rd_u64(&data_of(&c1, float_key), 17), k0 + 100_000 + left1, "lifecycle r16 fee-only-leftover contributions");
                            assert_eq!(lam_of(&c1, pool), pool0 - amt, "lifecycle r16 fee-only-leftover pool");
                            println!("P3B fee-only-leftover: amount={amt} txc=0 K={k1} to_relayer={k1} leftover={left1}");
                        }
                    }
                }
                _ => {}
            };
            run_live_spend(
                &m, &mut s, pool, notetree_key, config_key, float_key, system,
                relayer, &format!("out/notetree-e2e/{dir}/cached"), &format!("out/notetree-e2e/{dir}/full"),
                42, dir, false, &mut relayed_hook,
            );
        }

        // 6c. Private transfer, P3a fee-only (F1): the proof names the float PDA and pub_amount = the 0.0001 SOL fee.
        //     Direct (session payer = prover), so K = 0 and the whole amount goes to the float. Appends c_xfer at index 5.
        let pool_lam_before = live_store[0].1.lamports;
        let tracked_before = rd_u64(&live_store[0].1.data, 92);
        let (_, q4_max, b4) = run_live_spend(
            &m, &mut live_store, pool, notetree_key, config_key, float_key, system,
            payer, "out/notetree-e2e/private-xfer/cached", "out/notetree-e2e/private-xfer/full",
            42, "private-xfer", false, &mut fee_only_hook,
        );
        max = max.max(q4_max);
        assert_eq!(b4.pub_sign, 0);
        assert_eq!(b4.pub_amount, 100_000);
        assert_eq!(b4.recipient, float_key, "lifecycle p3a fee-only recipient");
        assert_eq!(live_store[0].1.lamports, pool_lam_before - 100_000, "lifecycle p3a private-xfer-fee");
        assert_eq!(rd_u64(&live_store[0].1.data, 92), tracked_before - 100_000, "lifecycle p3a private-xfer-fee");
        assert_eq!(live_store[3].1.lamports, float_start + 400_000, "lifecycle p3a private-xfer-fee");
        assert_eq!(rd_u64(&live_store[3].1.data, 17), contrib0 + 200_000, "lifecycle p3a private-xfer-fee");
        assert_eq!(rd_u32(&live_store[1].1.data, 4), 6, "crowd counter == 6 after private transfer");
        assert_eq!(rd_u64(&live_store[0].1.data, 84), 6);
        // V7-B2-I1 (reviewer B2 review): past the deadline anyone may send op 45 for a pause-refused session (the payer
        // does not sign, a[1] stays writable), and the stake still goes back to the payer. Before the deadline the
        // same unsigned op 45 is refused (G_RECLAIM_EARLY), so the row below is the expired path.
        {
            let (fz, mut rec) = v7_late_reclaim_slot.take().expect("v7 pause-refused session stashed by the top-up hook");
            rec.accounts[1].is_signer = false;
            assert!(rec.accounts[1].is_writable && rec.accounts[1].pubkey == payer_b);
            let mut rz = subset(&fz, &rec);
            assert_eq!(m.sysvars.clock.slot, 100);
            control(&m, &rz, &rec, 81);
            m.sysvars.clock.slot = 100 + 9_001;
            let stake = rz.iter().find(|(k, _)| *k == rec.accounts[7].pubkey).unwrap().1.lamports;
            let held: u64 = rec.accounts[2..8].iter().map(|k| rz.iter().find(|(x, _)| *x == k.pubkey).unwrap().1.lamports).sum();
            let lam = |s: &[(Pubkey, Account)], k: Pubkey| s.iter().find(|(x, _)| *x == k).unwrap().1.lamports;
            let (pp, fp, pl) = (lam(&rz, payer_b), lam(&rz, float_key), lam(&rz, pool));
            invoke(&m, &mut rz, &rec, "v7-pause-refused-reclaim-late-unsigned");
            m.sysvars.clock.slot = 100;
            assert!(rz.iter().find(|(k, _)| *k == rec.accounts[5].pubkey).unwrap().1.data.is_empty(), "v7 late unsigned reclaim closes the session");
            assert_eq!(lam(&rz, pool), pl, "v7 late unsigned reclaim: pool unchanged");
            assert_eq!((lam(&rz, payer_b), lam(&rz, float_key)), (pp + stake, fp + held - stake), "v7 late unsigned reclaim: stake {stake} back to the payer");
            println!("V7-B2-I1: past the deadline an unsigned op 45 on the pause-refused session returned the stake {stake} to the payer");
        }
    }

    // ---- 7. Governance tests (float_target, value_cap 48h timelock, float withdrawal, suite switch + T128 live exit) ----
    let set_ft_ix = |signer: Pubkey, signs: bool, action: u8, ft: u64| -> Instruction {
        let mut d = vec![49, action];
        d.extend(ft.to_le_bytes());
        Instruction::new_with_bytes(program(), &d, vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(signer, signs)])
    };
    let cap_ix = |signer: Pubkey, signs: bool, action: u8, cap: u64| -> Instruction {
        let mut d = vec![50, action];
        d.extend(cap.to_le_bytes());
        Instruction::new_with_bytes(program(), &d, vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(signer, signs)])
    };
    let mut gov_accs = vec![
        (config_key, config_acc.clone()),
        (float_key, accounts[11].1.clone()),
        (gov_vault, Account::default()),
        (attacker, Account::default()),
        (stranger, acct(vec![], Pubkey::default())),
    ];
    {
        // Freeze 2 P2: Config v2. A v1 Config and an unknown version are both refused.
        for v in [1u8, 3] {
            let mut bad = gov_accs.clone();
            bad[0].1.data[0] = v;
            control(&m, &subset(&bad, &set_ft_ix(gov_vault, true, 0, 1_400_000_000)), &set_ft_ix(gov_vault, true, 0, 1_400_000_000), 48);
        }
    }
    control(&m, &subset(&gov_accs, &cap_ix(gov_vault, true, 3, 5_000_000_000)), &cap_ix(gov_vault, true, 3, 5_000_000_000), 52);
    control(&m, &subset(&gov_accs, &set_ft_ix(attacker, true, 0, 1_400_000_000)), &set_ft_ix(attacker, true, 0, 1_400_000_000), 51);
    control(&m, &subset(&gov_accs, &set_ft_ix(gov_vault, false, 0, 1_400_000_000)), &set_ft_ix(gov_vault, false, 0, 1_400_000_000), 51);
    {
        let ix = set_ft_ix(gov_vault, true, 0, 1_400_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-set-float-target");
        merge(&mut gov_accs, sub);
        assert_eq!(rd_u64(&gov_accs[0].1.data, 40), 1_400_000_000, "a higher float target applies now");
    }
    {
        let ix = set_ft_ix(gov_vault, true, 0, 1_000_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-schedule-float-lower");
        merge(&mut gov_accs, sub);
        assert_eq!(rd_u64(&gov_accs[0].1.data, 40), 1_400_000_000, "lifecycle float timelock missing");
    }
    m.sysvars.clock.unix_timestamp = 1_700_000_000;
    {
        let ix = cap_ix(gov_vault, true, 0, 5_000_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-propose-cap-raise");
        merge(&mut gov_accs, sub);
    }
    m.sysvars.clock.unix_timestamp = 1_700_000_000 + CAP_TIMELOCK_SECS - 1;
    control(&m, &subset(&gov_accs, &cap_ix(gov_vault, true, 1, 5_000_000_000)), &cap_ix(gov_vault, true, 1, 5_000_000_000), 54);
    control(&m, &subset(&gov_accs, &set_ft_ix(gov_vault, true, 1, 1_000_000_000)), &set_ft_ix(gov_vault, true, 1, 1_000_000_000), 54);
    m.sysvars.clock.unix_timestamp = 1_700_000_000 + CAP_TIMELOCK_SECS;
    control(&m, &subset(&gov_accs, &cap_ix(gov_vault, true, 1, 4_999_999_999)), &cap_ix(gov_vault, true, 1, 4_999_999_999), 53);
    {
        let ix = cap_ix(gov_vault, true, 1, 5_000_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-activate-cap-raise");
        merge(&mut gov_accs, sub);
    }
    {
        let ix = cap_ix(gov_vault, true, 0, 1_500_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-lower-cap-immediate");
        merge(&mut gov_accs, sub);
    }
    {
        let ix = set_ft_ix(gov_vault, true, 1, 1_000_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-activate-float-lower");
        merge(&mut gov_accs, sub);
        assert_eq!(rd_u64(&gov_accs[0].1.data, 40), 1_000_000_000, "float lower activates after 48 h");
    }
    let wfloat_ix = |signer: Pubkey, signs: bool, action: u8, to: Pubkey, amount: u64| -> Instruction {
        let mut d = vec![51, action];
        d.extend(amount.to_le_bytes());
        Instruction::new_with_bytes(
            program(),
            &d,
            vec![
                AccountMeta::new(config_key, false),
                AccountMeta::new(float_key, false),
                AccountMeta::new_readonly(signer, signs),
                AccountMeta::new(to, false),
            ],
        )
    };
    control(
        &m,
        &subset(&gov_accs, &wfloat_ix(attacker, true, 0, stranger, 100_000_000)),
        &wfloat_ix(attacker, true, 0, stranger, 100_000_000),
        51,
    );
    let avail = gov_accs[1].1.lamports - float_min;
    let float_before = gov_accs[1].1.lamports;
    let stranger_before = gov_accs[4].1.lamports;
    {
        let mut over = gov_accs.clone();
        let ts = m.sysvars.clock.unix_timestamp;
        let ix = wfloat_ix(gov_vault, true, 0, stranger, avail + 1);
        let mut sub = subset(&over, &ix);
        invoke(&m, &mut sub, &ix, "gov-schedule-withdraw-over-floor");
        merge(&mut over, sub);
        m.sysvars.clock.unix_timestamp = ts + CAP_TIMELOCK_SECS;
        control(
            &m,
            &subset(&over, &wfloat_ix(gov_vault, true, 1, stranger, avail + 1)),
            &wfloat_ix(gov_vault, true, 1, stranger, avail + 1),
            55,
        );
        m.sysvars.clock.unix_timestamp = ts;
    }
    let scheduled_at = m.sysvars.clock.unix_timestamp;
    {
        let ix = wfloat_ix(gov_vault, true, 0, stranger, 100_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-schedule-withdraw-float");
        merge(&mut gov_accs, sub);
        assert_eq!(gov_accs[1].1.lamports, float_before, "op 51 schedule does not move lamports");
        assert_eq!(gov_accs[4].1.lamports, stranger_before, "op 51 schedule does not pay the recipient");
        assert_eq!(gov_accs[0].1.data[1], 51, "op 51 schedule records the move");
        assert_eq!(rd_u64(&gov_accs[1].1.data, 25), 100_000_000, "op 51 schedule records the amount");
        assert_eq!(
            i64::from_le_bytes(gov_accs[0].1.data[160..168].try_into().unwrap()),
            scheduled_at + CAP_TIMELOCK_SECS,
            "op 51 schedule waits 48 h"
        );
    }
    {
        let mut cancelled = gov_accs.clone();
        let ix = wfloat_ix(gov_vault, true, 2, stranger, 100_000_000);
        let mut sub = subset(&cancelled, &ix);
        invoke(&m, &mut sub, &ix, "gov-cancel-withdraw-float");
        merge(&mut cancelled, sub);
        assert_eq!(cancelled[0].1.data[1], 0, "op 51 cancel clears the move");
        assert_eq!(rd_u64(&cancelled[1].1.data, 25), 0, "op 51 cancel clears the amount");
        assert_eq!(cancelled[1].1.lamports, float_before, "op 51 cancel does not move lamports");
        control(
            &m,
            &subset(&cancelled, &wfloat_ix(gov_vault, true, 1, stranger, 100_000_000)),
            &wfloat_ix(gov_vault, true, 1, stranger, 100_000_000),
            53,
        );
    }
    m.sysvars.clock.unix_timestamp = scheduled_at + CAP_TIMELOCK_SECS - 1;
    {
        let ix = wfloat_ix(gov_vault, true, 1, stranger, 100_000_000);
        let r = exec(&m, &ix, &subset(&gov_accs, &ix));
        assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(154))", "lifecycle withdraw timelock missing");
        assert_eq!(gov_accs[1].1.lamports, float_before, "an early op 51 activate does not move lamports");
    }
    m.sysvars.clock.unix_timestamp = scheduled_at + CAP_TIMELOCK_SECS;
    {
        let ix = wfloat_ix(gov_vault, true, 1, stranger, 100_000_000);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-withdraw-float");
        merge(&mut gov_accs, sub);
    }
    assert_eq!(gov_accs[1].1.lamports, float_before - 100_000_000, "op 51 pays the scheduled amount");
    assert_eq!(gov_accs[4].1.lamports, stranger_before + 100_000_000, "op 51 pays the recipient");
    assert_eq!(gov_accs[0].1.data[1], 0, "op 51 activate clears the move");
    assert_eq!(rd_u64(&gov_accs[1].1.data, 25), 0, "op 51 activate clears the amount");
    assert_eq!(rd_u64(&gov_accs[1].1.data, 17), 100_000, "op 51 leaves the contribution counter");
    m.sysvars.clock.unix_timestamp = scheduled_at;

    // Contribution rate, timelocked withdrawal, and migrate. Copies only: the T128 exit below
    // still needs the live contribution of 100_000.
    {
        let saved_clock = m.sysvars.clock.unix_timestamp;
        let base_ts = 1_800_000_000i64;
        m.sysvars.clock.unix_timestamp = base_ts;
        let rate = |signer: Pubkey, signs: bool, action: u8, v: u64| -> Instruction {
            let mut d = vec![60, action];
            d.extend(v.to_le_bytes());
            Instruction::new_with_bytes(
                program(),
                &d,
                vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(signer, signs)],
            )
        };
        let mut side = vec![
            (config_key, gov_accs[0].1.clone()),
            (gov_vault, Account::default()),
            (attacker, Account::default()),
        ];
        control(&m, &subset(&side, &rate(gov_vault, true, 0, 1_000_001)), &rate(gov_vault, true, 0, 1_000_001), 75);
        control(&m, &subset(&side, &rate(attacker, true, 0, 50_000)), &rate(attacker, true, 0, 50_000), 51);
        {
            let ix = rate(gov_vault, true, 0, 50_000);
            let mut sub = subset(&side, &ix);
            invoke(&m, &mut sub, &ix, "contrib-lower-now");
            merge(&mut side, sub);
            assert_eq!(rd_u64(&side[0].1.data, 104), 50_000, "a lower contribution applies now");
        }
        {
            let ix = rate(gov_vault, true, 0, 0);
            let mut sub = subset(&side, &ix);
            invoke(&m, &mut sub, &ix, "contrib-off");
            merge(&mut side, sub);
            assert_eq!(rd_u64(&side[0].1.data, 104), 0, "contribution can be turned off");
        }
        {
            let ix = rate(gov_vault, true, 0, 200_000);
            let mut sub = subset(&side, &ix);
            invoke(&m, &mut sub, &ix, "contrib-schedule-raise");
            merge(&mut side, sub);
            assert_eq!(rd_u64(&side[0].1.data, 104), 0, "a higher contribution waits 48 h");
            assert_eq!(rd_u64(&side[0].1.data, 112), 200_000);
        }
        m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS - 1;
        control(&m, &subset(&side, &rate(gov_vault, true, 1, 200_000)), &rate(gov_vault, true, 1, 200_000), 54);
        m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS;
        {
            let ix = rate(gov_vault, true, 1, 200_000);
            let mut sub = subset(&side, &ix);
            invoke(&m, &mut sub, &ix, "contrib-activate-raise");
            merge(&mut side, sub);
            assert_eq!(rd_u64(&side[0].1.data, 104), 200_000, "contribution raise activates after 48 h");
            assert_eq!(rd_u64(&side[0].1.data, 112), 0);
        }
        // ---- Freeze 2 P2: op 63 session deadline. Both directions wait 48 h; bounds at proposal and activation.
        {
            m.sysvars.clock.unix_timestamp = base_ts;
            let dl = |signer: Pubkey, signs: bool, action: u8, v: u16| -> Instruction {
                let mut d = vec![63, action];
                d.extend(v.to_le_bytes());
                Instruction::new_with_bytes(program(), &d, vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(signer, signs)])
            };
            fn run(m: &Mollusk, side: &mut Vec<(Pubkey, Account)>, ix: &Instruction, label: &str) {
                let mut sub = subset(side, ix);
                invoke(m, &mut sub, ix, label);
                merge(side, sub);
            }
            let mut dside = vec![(config_key, gov_accs[0].1.clone()), (gov_vault, Account::default()), (attacker, Account::default())];
            assert_eq!(rd_u16(&dside[0].1.data, 168), 9_000);
            // deadline-bounds at the proposal
            for v in [749u16, 9_001, 0] {control(&m, &subset(&dside, &dl(gov_vault, true, 0, v)), &dl(gov_vault, true, 0, v), 88);}
            control(&m, &subset(&dside, &dl(attacker, true, 0, 750)), &dl(attacker, true, 0, 750), 51);
            control(&m, &subset(&dside, &dl(gov_vault, true, 3, 750)), &dl(gov_vault, true, 3, 750), 52);
            // deadline-shorter-timelock: 750 waits 48 h
            run(&m, &mut dside, &dl(gov_vault, true, 0, 750), "deadline-schedule-shorter");
            assert_eq!(rd_u16(&dside[0].1.data, 168), 9_000, "lifecycle p2 deadline-shorter-timelock");
            assert_eq!(rd_u16(&dside[0].1.data, 170), 750);
            assert_eq!(i64::from_le_bytes(dside[0].1.data[172..180].try_into().unwrap()), base_ts + CAP_TIMELOCK_SECS);
            m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS - 1;
            control(&m, &subset(&dside, &dl(gov_vault, true, 1, 750)), &dl(gov_vault, true, 1, 750), 54);
            m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS;
            control(&m, &subset(&dside, &dl(gov_vault, true, 1, 751)), &dl(gov_vault, true, 1, 751), 53);
            run(&m, &mut dside, &dl(gov_vault, true, 1, 750), "deadline-activate-shorter");
            assert_eq!(rd_u16(&dside[0].1.data, 168), 750, "lifecycle p2 deadline-shorter-timelock");
            assert_eq!(rd_u16(&dside[0].1.data, 170), 0);
            // deadline-longer-timelock: 9,000 waits 48 h too
            let t1 = base_ts + CAP_TIMELOCK_SECS;
            run(&m, &mut dside, &dl(gov_vault, true, 0, 9_000), "deadline-schedule-longer");
            assert_eq!(rd_u16(&dside[0].1.data, 168), 750, "lifecycle p2 deadline-longer-timelock");
            m.sysvars.clock.unix_timestamp = t1 + CAP_TIMELOCK_SECS - 1;
            control(&m, &subset(&dside, &dl(gov_vault, true, 1, 9_000)), &dl(gov_vault, true, 1, 9_000), 54);
            // deadline-eta-replace-cancel: a new proposal replaces the pending one and restarts the clock; cancel clears it.
            run(&m, &mut dside, &dl(gov_vault, true, 0, 8_000), "deadline-replace");
            assert_eq!(rd_u16(&dside[0].1.data, 170), 8_000, "lifecycle p2 deadline-eta-replace");
            assert_eq!(i64::from_le_bytes(dside[0].1.data[172..180].try_into().unwrap()), t1 + 2 * CAP_TIMELOCK_SECS - 1);
            m.sysvars.clock.unix_timestamp = t1 + CAP_TIMELOCK_SECS;
            control(&m, &subset(&dside, &dl(gov_vault, true, 1, 9_000)), &dl(gov_vault, true, 1, 9_000), 53);
            control(&m, &subset(&dside, &dl(gov_vault, true, 1, 8_000)), &dl(gov_vault, true, 1, 8_000), 54);
            run(&m, &mut dside, &dl(gov_vault, true, 2, 0), "deadline-cancel");
            assert_eq!(rd_u16(&dside[0].1.data, 170), 0, "lifecycle p2 deadline-cancel");
            assert_eq!(i64::from_le_bytes(dside[0].1.data[172..180].try_into().unwrap()), 0);
            m.sysvars.clock.unix_timestamp = t1 + 3 * CAP_TIMELOCK_SECS;
            control(&m, &subset(&dside, &dl(gov_vault, true, 1, 8_000)), &dl(gov_vault, true, 1, 8_000), 53);
            // deadline-bounds at activation: an out-of-range pending value (only reachable by corruption) is refused.
            dside[0].1.data[170..172].copy_from_slice(&9_001u16.to_le_bytes());
            dside[0].1.data[172..180].copy_from_slice(&(t1).to_le_bytes());
            control(&m, &subset(&dside, &dl(gov_vault, true, 1, 9_001)), &dl(gov_vault, true, 1, 9_001), 88);
            // 750 and 9,000 accepted: done above. Wrong data length refused.
            let mut short_ix = dl(gov_vault, true, 0, 750);
            short_ix.data.pop();
            control(&m, &subset(&dside, &short_ix), &short_ix, 52);
            m.sysvars.clock.unix_timestamp = base_ts;
        }

        let mut locked = vec![
            (config_key, gov_accs[0].1.clone()),
            (float_key, gov_accs[1].1.clone()),
            (gov_vault, Account::default()),
            (stranger, acct(vec![], Pubkey::default())),
        ];
        locked[1].1.lamports = float_min + 50_000;
        wr_u64(&mut locked[1].1.data, 1, 0);
        wr_u64(&mut locked[1].1.data, 9, 0);
        wr_u64(&mut locked[1].1.data, 17, 50_000);
        for amount in [1u64, 50_000] {
            let mut one = locked.clone();
            let ts = m.sysvars.clock.unix_timestamp;
            let ix = wfloat_ix(gov_vault, true, 0, stranger, amount);
            let mut sub = subset(&one, &ix);
            invoke(&m, &mut sub, &ix, "gov-schedule-locked-withdraw");
            merge(&mut one, sub);
            m.sysvars.clock.unix_timestamp = ts + CAP_TIMELOCK_SECS;
            control(
                &m,
                &subset(&one, &wfloat_ix(gov_vault, true, 1, stranger, amount)),
                &wfloat_ix(gov_vault, true, 1, stranger, amount),
                72,
            );
            m.sysvars.clock.unix_timestamp = ts;
        }

        let move_ix = |op: u8, action: u8, signer: Pubkey, signs: bool, to: Pubkey| -> Instruction {
            let mut metas = vec![
                AccountMeta::new(config_key, false),
                AccountMeta::new(float_key, false),
                AccountMeta::new_readonly(signer, signs),
                AccountMeta::new(to, false),
            ];
            if op == 62 { metas.push(AccountMeta::new(pool, false)); }
            Instruction::new_with_bytes(program(), &[op, action], metas)
        };
        let dest = Pubkey::new_from_array([0xD6; 32]);
        let other = Pubkey::new_from_array([0xE6; 32]);
        let mut mv = vec![
            (config_key, gov_accs[0].1.clone()),
            (float_key, gov_accs[1].1.clone()),
            (gov_vault, Account::default()),
            (dest, Account { lamports: 1_000_000, ..acct(vec![], Pubkey::default()) }),
            (other, Account { lamports: 1_000_000, ..acct(vec![], Pubkey::default()) }),
            (attacker, Account::default()),
            (pool, accounts[0].1.clone()),
        ];
        mv[1].1.lamports = float_min + 100_000;
        wr_u64(&mut mv[1].1.data, 1, 0);
        wr_u64(&mut mv[1].1.data, 9, 0);
        wr_u64(&mut mv[1].1.data, 17, 100_000);
        m.sysvars.clock.unix_timestamp = base_ts;
        // Ops 51, 61, and 62 share one slot. A second schedule is refused, and cancel clears only
        // the kind it names. This copy is not the live float the success path below still uses.
        {
            let stamp = |accs: &[(Pubkey, Account)]| {
                let cfg = &accs.iter().find(|(k, _)| *k == config_key).unwrap().1.data;
                let fl = &accs.iter().find(|(k, _)| *k == float_key).unwrap().1;
                (
                    cfg[1],
                    cfg[128..160].to_vec(),
                    i64::from_le_bytes(cfg[160..168].try_into().unwrap()),
                    rd_u64(&fl.data, 25),
                    fl.lamports,
                )
            };
            let refuse = |accs: &[(Pubkey, Account)], ix: &Instruction, msg: &str| {
                let before = stamp(accs);
                let r = exec(&m, ix, &subset(accs, ix));
                assert_eq!(format!("{:?}", r.raw_result), "Err(Custom(153))", "{msg}");
                assert_eq!(stamp(accs), before, "{msg}");
            };
            let schedule = |op: u8, to: Pubkey| -> Instruction {
                if op == 51 { wfloat_ix(gov_vault, true, 0, to, 100_000_000) } else { move_ix(op, 0, gov_vault, true, to) }
            };
            let cancel = |op: u8, to: Pubkey| -> Instruction {
                if op == 51 { wfloat_ix(gov_vault, true, 2, to, 100_000_000) } else { move_ix(op, 2, gov_vault, true, to) }
            };
            for pending in [51u8, 61, 62] {
                let mut slot = mv.clone();
                let ix = schedule(pending, dest);
                let mut sub = subset(&slot, &ix);
                invoke(&m, &mut sub, &ix, "move-slot-schedule");
                merge(&mut slot, sub);
                let held = stamp(&slot);
                assert_eq!(held.0, pending, "lifecycle move overwrite missing");
                for challenger in [51u8, 61, 62] {
                    let again = schedule(challenger, other);
                    refuse(&slot, &again, "lifecycle move overwrite missing");
                    if challenger != pending {
                        refuse(&slot, &cancel(challenger, dest), "lifecycle move cancel scoped missing");
                    }
                }
                assert_eq!(stamp(&slot), held, "lifecycle move overwrite missing");
                let ix = cancel(pending, dest);
                let mut sub = subset(&slot, &ix);
                invoke(&m, &mut sub, &ix, "move-slot-cancel-own");
                merge(&mut slot, sub);
                assert_eq!(slot.iter().find(|(k, _)| *k == config_key).unwrap().1.data[1], 0, "lifecycle move cancel scoped missing");
                assert_eq!(rd_u64(&slot.iter().find(|(k, _)| *k == float_key).unwrap().1.data, 25), 0, "lifecycle move cancel scoped missing");
                let ix = cancel(pending, other);
                let mut sub = subset(&slot, &ix);
                invoke(&m, &mut sub, &ix, "move-slot-cancel-empty");
                merge(&mut slot, sub);
                assert_eq!(slot.iter().find(|(k, _)| *k == config_key).unwrap().1.data[1], 0, "lifecycle move cancel scoped missing");
            }
        }
        control(&m, &subset(&mv, &move_ix(61, 0, attacker, true, dest)), &move_ix(61, 0, attacker, true, dest), 51);
        {
            let ix = move_ix(61, 0, gov_vault, true, dest);
            let mut sub = subset(&mv, &ix);
            invoke(&m, &mut sub, &ix, "contrib-schedule-withdraw");
            merge(&mut mv, sub);
            assert_eq!(mv[0].1.data[1], 61);
            assert_eq!(i64::from_le_bytes(mv[0].1.data[160..168].try_into().unwrap()), base_ts + CAP_TIMELOCK_SECS);
        }
        m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS - 1;
        control(&m, &subset(&mv, &move_ix(61, 1, gov_vault, true, dest)), &move_ix(61, 1, gov_vault, true, dest), 54);
        wr_u64(&mut mv[1].1.data, 1, 100_000);
        m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS;
        control(&m, &subset(&mv, &move_ix(61, 1, gov_vault, true, dest)), &move_ix(61, 1, gov_vault, true, dest), 73);
        wr_u64(&mut mv[1].1.data, 1, 0);
        {
            let ix = move_ix(61, 1, gov_vault, true, dest);
            let mut sub = subset(&mv, &ix);
            invoke(&m, &mut sub, &ix, "contrib-withdraw");
            merge(&mut mv, sub);
            assert_eq!(mv[3].1.lamports, 1_000_000 + 100_000, "contribution withdraw pays the counter");
            assert_eq!(rd_u64(&mv[1].1.data, 17), 0);
            assert_eq!(mv[1].1.lamports, float_min);
            assert_eq!(mv[0].1.data[1], 0);
        }

        mv[1].1.lamports = float_min + 100_000;
        wr_u64(&mut mv[1].1.data, 17, 100_000);
        wr_u64(&mut mv[1].1.data, 1, 0);
        wr_u64(&mut mv[1].1.data, 9, 0);
        m.sysvars.clock.unix_timestamp = base_ts;
        {
            let four = Instruction::new_with_bytes(
                program(),
                &[62, 0],
                vec![
                    AccountMeta::new(config_key, false),
                    AccountMeta::new(float_key, false),
                    AccountMeta::new_readonly(gov_vault, true),
                    AccountMeta::new(dest, false),
                ],
            );
            control(&m, &subset(&mv, &four), &four, 52);
        }
        {
            let ix = move_ix(62, 0, gov_vault, true, dest);
            let mut sub = subset(&mv, &ix);
            invoke(&m, &mut sub, &ix, "float-schedule-migrate");
            merge(&mut mv, sub);
        }
        m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS - 1;
        control(&m, &subset(&mv, &move_ix(62, 1, gov_vault, true, dest)), &move_ix(62, 1, gov_vault, true, dest), 54);
        m.sysvars.clock.unix_timestamp = base_ts + CAP_TIMELOCK_SECS;
        control(&m, &subset(&mv, &move_ix(62, 1, attacker, true, dest)), &move_ix(62, 1, attacker, true, dest), 51);
        control(&m, &subset(&mv, &move_ix(62, 1, gov_vault, true, other)), &move_ix(62, 1, gov_vault, true, other), 53);
        wr_u64(&mut mv[1].1.data, 1, 1);
        control(&m, &subset(&mv, &move_ix(62, 1, gov_vault, true, dest)), &move_ix(62, 1, gov_vault, true, dest), 73);
        wr_u64(&mut mv[1].1.data, 1, 0);
        wr_u64(&mut mv[1].1.data, 9, 1);
        control(&m, &subset(&mv, &move_ix(62, 1, gov_vault, true, dest)), &move_ix(62, 1, gov_vault, true, dest), 73);
        wr_u64(&mut mv[1].1.data, 9, 0);
        mv[1].1.lamports = float_min;
        control(&m, &subset(&mv, &move_ix(62, 1, gov_vault, true, dest)), &move_ix(62, 1, gov_vault, true, dest), 52);
        mv[1].1.lamports = float_min + 100_000;
        {
            let before = mv[3].1.lamports;
            let ix = move_ix(62, 1, gov_vault, true, dest);
            let mut sub = subset(&mv, &ix);
            invoke(&m, &mut sub, &ix, "float-migrate");
            merge(&mut mv, sub);
            assert_eq!(mv[3].1.lamports, before + 100_000, "migrate sends the surplus");
            assert_eq!(mv[1].1.lamports, float_min);
            assert_eq!(rd_u64(&mv[1].1.data, 17), 0);
            assert_eq!(mv[0].1.data[1], 0);
        }
        m.sysvars.clock.unix_timestamp = saved_clock;
    }

    // Governance security-suite switch (op 52: T192 -> T128 -> live T128 deposit+exit -> T192)
    let suite_ix = |signer: Pubkey, signs: bool, action: u8, sid: u8, mq: u8, slots: u16| -> Instruction {
        let mut d = vec![52, action, sid, mq];
        d.extend(slots.to_le_bytes());
        Instruction::new_with_bytes(program(), &d, vec![AccountMeta::new(config_key, false), AccountMeta::new_readonly(signer, signs)])
    };
    control(&m, &subset(&gov_accs, &suite_ix(gov_vault, true, 0, 0, 28, 0)), &suite_ix(gov_vault, true, 0, 0, 28, 0), 57);
    // P1a: the cached suites (1 T128/2048 slots, 2 T192/3072 slots) are retired.
    for (sid, mq, slots) in [(1u8, 28u8, 2048u16), (2, 42, 3072), (3, 28, 2048), (4, 42, 3072)] {
        let ix = suite_ix(gov_vault, true, 0, sid, mq, slots);
        control(&m, &subset(&gov_accs, &ix), &ix, 57);
    }
    {
        let ix = suite_ix(gov_vault, true, 0, 3, 28, 0);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-schedule-t128");
        merge(&mut gov_accs, sub);
        assert_eq!(gov_accs[0].1.data[72], 4, "lifecycle suite timelock missing");
        assert_eq!(gov_accs[0].1.data[73], 42, "lifecycle suite timelock missing");
    }
    {
        let ix = suite_ix(gov_vault, true, 2, 0, 0, 0);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-cancel-suite");
        merge(&mut gov_accs, sub);
    }
    control(&m, &subset(&gov_accs, &suite_ix(gov_vault, true, 1, 3, 28, 0)), &suite_ix(gov_vault, true, 1, 3, 28, 0), 53);
    {
        let ix = suite_ix(gov_vault, true, 0, 3, 28, 0);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-schedule-t128-again");
        merge(&mut gov_accs, sub);
        assert_eq!(gov_accs[0].1.data[72], 4, "lifecycle suite timelock missing");
    }
    m.sysvars.clock.unix_timestamp = 1_700_000_000 + 2 * CAP_TIMELOCK_SECS - 1;
    control(&m, &subset(&gov_accs, &suite_ix(gov_vault, true, 1, 3, 28, 0)), &suite_ix(gov_vault, true, 1, 3, 28, 0), 54);
    m.sysvars.clock.unix_timestamp = 1_700_000_000 + 2 * CAP_TIMELOCK_SECS;
    {
        let ix = suite_ix(gov_vault, true, 1, 3, 28, 0);
        let mut sub = subset(&gov_accs, &ix);
        invoke(&m, &mut sub, &ix, "gov-switch-to-t128");
        merge(&mut gov_accs, sub);
        assert_eq!(gov_accs[0].1.data[72], 3, "suite lower activates after 48 h");
        assert_eq!(gov_accs[0].1.data[73], 28, "suite lower activates after 48 h");
    }
    if let Ok(c128_raw) = fs::read("out/notetree-e2e/deposit-128.bin") {
        let c128: [u8; 36] = c128_raw.try_into().unwrap();
        let mut s128 = vec![
            (payer, Account { lamports: 10_000_000_000, ..acct(vec![], Pubkey::default()) }),
            (pool, Account::default()),
            (notetree_key, Account::default()),
            (config_key, gov_accs[0].1.clone()),
            // r16: 0.7 SOL at 6,960 x 1.0, scaled with rent(0) for higher schedules (one T128 session must fit).
            (float_key, Account { lamports: float_min + 700_000_000u64.max(700_000_000 * crate::rent_formula(0) / 890_880), ..float_acc.clone() }),
            system_acc.clone(),
            (program_data_pda(), program_data_account(&payer)),
        ];
        {
            let ix = init_pool_ix(500_000_000);
            let mut sub = subset(&s128, &ix);
            invoke(&m, &mut sub, &ix, "t128-init-pool-tree");
            merge(&mut s128, sub);
        }
        {
            let (pre128, leaf128) = pre_and_leaf(0xD1, 1_000_000_000);
            assert_eq!(leaf128, c128, "t128 deposit pre-image must open deposit-128.bin");
            let pend = crate::notes::pending_pda(&leaf128);
            s128.push((pend, Account { lamports: 1, ..Account::default() }));
            s128.push((crate::notes::seen_pda(&leaf128), Account { lamports: 1, ..Account::default() }));
            let ix = deposit_ix(payer, 1_000_000_000, &pre128, &leaf128);
            let mut sub = subset(&s128, &ix);
            invoke(&m, &mut sub, &ix, "t128-deposit-bind");
            merge(&mut s128, sub);
            let ax = append_ix(payer, &leaf128);
            let mut sub = subset(&s128, &ax);
            invoke(&m, &mut sub, &ax, "t128-deposit-append");
            merge(&mut s128, sub);
        }
        let (_, q128_max, _) = run_live_spend(
            &m, &mut s128, pool, notetree_key, config_key, float_key, system,
            payer, "out/notetree-e2e/t128-exit/cached", "out/notetree-e2e/t128-exit/full",
            28, "t128-live", false, &mut |_, _, _| {},
        );
        max = max.max(q128_max);
        assert_eq!(rd_u32(&s128[2].1.data, 4), 2, "T128 crowd counter == 2");
        assert_bucket_counters_stay_zero(&s128[2].1.data);
    }

    let (rent_rate, rent_threshold) = crate::rent_schedule();
    let evidence = format!(
        "{{\"deposit_cu_max\":{deposit_cu_max},\"op53_cu\":{op53_cu},\"op55_cu\":{op55_cu},\"payout_cu\":{payout_cu},\"query_cu_total\":{query_total},\"query_max\":{max},\"proof_stream_bytes\":{proof_stream_bytes},\"temporary_rent\":{rent_total},\"payer_stake\":{stake},\"pool_fronted_phase1\":{phase1_fronted},\"pool_fronted_phase2\":{phase2_fronted},\"pool_fronted_peak\":{peak_fronted},\"notetree_rent\":{notetree_min},\"pool_rent\":{pool_min},\"rent_rate\":{rent_rate},\"rent_threshold\":{rent_threshold},\"nullifier_rent\":{permanent_rent},\"heap\":262144,\"limit\":1400000}}"
    );
    fs::write("out/round4/lifecycle.json", evidence).unwrap();
    println!("{}", pause_shadow_summary());
    println!("{}", fee_shadow_summary());
    {
        let rows = FEE_ROWS.lock().unwrap();
        for k in ["op41-wallet", "op41-wrong-wallet", "op41-wallet-missing", "op41-wallet-unset", "op41-wallet-readonly", "op41-fallback-under-rent", "op55-wallet", "op55-wrong-wallet", "op55-wallet-readonly", "op55-float-while-set", "op55-wrong-float-slot", "op55-empty-fee-wallet-appends-via-float-self-paid", "op55-empty-fee-wallet-appends-via-float-relayed", "op41-program-owned-wallet", "op41-executable-wallet", "op41-system-data-wallet", "op55-program-owned-wallet", "op55-executable-wallet", "op55-system-data-wallet", "op41-alias-payer", "op41-alias-recipient", "op41-alias-payer-recipient", "op55-alias-depositor", "op55-alias-relayer"] {
            assert!(rows.get(k).copied().unwrap_or(0) > 0, "v7 fee shadow saw no {k} row");
        }
    }
    assert!(SHADOW_DEPOSIT.load(std::sync::atomic::Ordering::Relaxed) > 0 && SHADOW_TOPUP.load(std::sync::atomic::Ordering::Relaxed) > 0
        && SHADOW_TOPUP_PAY.load(std::sync::atomic::Ordering::Relaxed) > 0, "v7 pause shadow saw no entry");
    println!("{}", tree_shadow_summary());
    {
        let seen = TREE_SHADOW.lock().unwrap();
        for k in ["op41-slot12-tree0", "op53-slot2-tree0", "op55-slot2-tree0", "op55-slot7-treek", "op56-slot4-treek"] {
            assert!(seen.get(k).copied().unwrap_or(0) > 0, "v7r2 tree shadow never saw {k}: {seen:?}");
        }
    }
    println!(
        "LIFECYCLE SUMMARY: real-NoteTree(depth=20,ring=256) deposit_cu={deposit_cu_max} op53_cu={op53_cu} op55_cu={op55_cu} payout_cu={payout_cu} query_max={max} proof_stream_bytes={proof_stream_bytes} notetree_rent={notetree_min} peak_float={peak_fronted}"
    );
}
