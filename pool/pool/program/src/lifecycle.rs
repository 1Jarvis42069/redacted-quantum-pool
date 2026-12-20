//! Local proposal lifecycle + upgradable float/config governance (owner requirement 2026-11-26).
//! - Separate Float PDA (`[b"float-r4"]`, 64 B, versioned + reserved) fronts temporary session rent;
//!   anyone can top it up (op 48 or System Transfer). Session rent moves through ops 43/42/45.
//!   Governance can withdraw seeded principal after 48 h (op 51), withdraw contributions after 48 h (op 61),
//!   or migrate the surplus after 48 h when no session is open (op 62). No admin key.
//! - On-chain Config PDA (`[b"config-r4"]`, 168 B, versioned) holds `governance_vault`,
//!   `float_target`, `value_cap`, the live per-exit contribution, and the pending raises.
//!   Raising `value_cap` or the contribution requires a 48 h (`172_800` s) timelock; lowering is immediate.
//! - Pool PDA (`[b"pool-r4"]`, 104 B, versioned) holds user deposits only (never lent as float).
//!   Lamports above the rent plus the tracked deposits are surplus. Op 62 may migrate them.
use super::*;
use p3_symmetric::CryptographicHasher;
use p3_field::PrimeField32;
use pinocchio::cpi::{Seed,Signer};
use pinocchio::sysvars::{Sysvar,rent::Rent,clock::Clock};
/// Account layout version byte for Pool, Config, and Float accounts.
pub const ACCOUNT_VERSION:u8=1;
/// Pool PDA layout (104 B): version (1) | reserved_head (3) | current_root (36) | max_pub_amount (8) | last_commitment (36) | note_count (8) | tracked deposits (8) | active_tree (4).
/// V7 rollover: `note_count` counts every append in every tree (+1 each); `active_tree` [100..104] is the id of the tree
/// every append goes to (0 before the first rollover). `current_root` is the root after the latest append, whichever tree
/// took it: right after a seal it is still the sealed tree's final root (Pool.active already names the next tree) until
/// the first append into that tree (r29 I-2). Readers that pin it (`pinned_pool_root`) get a root that is in some
/// tree's ring; op 43 checks the root against the ring of the tree the session names.
pub const POOL_BYTES:usize=104;
/// Deposits and top-ups add to this. Exits and refunds subtract. Donations do not.
const POOL_TRACKED_OFF:usize=92;
/// NoteTree PDA layout (10,240 B = MAX_PERMITTED_DATA_INCREASE):
///   [0]           version: u8 (= 1)
///   [1]           depth: u8 (= 20)
///   [2..4]        ring_len: u16 LE (= 256)
///   [4..8]        next_index: u32 LE (0..=2^20; canonical crowd counter)
///   [8..12]       ring_head: u32 LE (0..ring_len)
///   [12..16]      root_count: u32 LE (>= 1; 1 at init for EMPTY_ROOT)
///   [16..20]      pending_deposits: u32 LE (step-1 deposits not yet appended)
///   [20..24]      tree_id: u32 LE (V7 rollover; 0 = tree 0, the legacy PDA [b"notetree-r4"])
///   [24]          hash_suite: u8 (0 = Poseidon2 KoalaBear W24, the only suite in this release)
///   [25]          state: u8 (0 active or standby, 1 SEALED_FULL: no more appends, ring frozen)
///   [26]          bump: u8 (tree k >= 1: the PDA bump of [b"notetree-r4", k LE]; tree 0: 0)
///   [27]          standby_ready: u8 (1 once tree id+1 exists; only then may the last slot be written)
///   [28..36]      sealed_slot: u64 LE (the slot of the append that filled the tree)
///   [36..40]      capacity: u32 LE (0 = TREE_CAPACITY; op 65 copies the active tree's value)
///   [40..64]      reserved_head: [u8; 24]
///   [64..784]     frontier: 20 x 36 B filled left subtrees
///   [784..10000]  root_ring: 256 x 36 B circular root-history buffer
///   [10000]       bucket_version: u8 (= 0; the counters below are not live)
///   [10001..10008] reserved
///   [10008..10136] bucket_counts: 16 x u64 LE power-of-two amount buckets. Nothing writes these.
///   [10136..10240] reserved_tail
pub const NOTETREE_BYTES:usize=10_240;
pub const ROOT_RING_LEN:usize=256;
pub const FRONTIER_OFF:usize=64;
pub const RING_OFF:usize=FRONTIER_OFF+pool_stmt::notetree::TREE_DEPTH*36;
/// Reserved for a later privacy-level counter. Version 0 means the sixteen counters are not incremented.
pub const NT_BUCKET_VERSION_OFF:usize=10_000;
pub const NT_BUCKET_COUNTERS_OFF:usize=10_008;
pub const NT_BUCKET_COUNT:usize=16;
const _:()=assert!(NT_BUCKET_COUNTERS_OFF+NT_BUCKET_COUNT*8<=NOTETREE_BYTES);
/// Notetree header: deposits reserved by op 53 and not yet appended by op 55. Pool-wide, on tree 0 only.
pub const NT_PENDING_OFF:usize=16;
/// V7 rollover header fields (tree-rollover.md section 3). All zero on every tree made before V7: tree 0, active,
/// no standby, full capacity.
pub const NT_ID_OFF:usize=20;
pub const NT_SUITE_OFF:usize=24;
pub const NT_STATE_OFF:usize=25;
pub const NT_BUMP_OFF:usize=26;
pub const NT_STANDBY_OFF:usize=27;
pub const NT_SEALED_SLOT_OFF:usize=28;
pub const NT_CAP_OFF:usize=36;
/// r29 I-3: tree 0's capacity in a `rehearsal` build (devnet/localnet only); op 65 copies it to every later tree.
#[cfg(feature="rehearsal")]
pub const REHEARSAL_CAP:u32=64;
#[cfg(all(feature="rehearsal",feature="cluster-mainnet-beta"))]
compile_error!("the rehearsal feature writes a small tree capacity and is never built for mainnet-beta");
pub const NT_SEALED_FULL:u8=1;
/// Pool [100..104]: the active tree's id.
pub const POOL_ACTIVE_OFF:usize=100;
const _:()=assert!(NT_CAP_OFF+4<=FRONTIER_OFF && POOL_ACTIVE_OFF+4==POOL_BYTES);
/// Pending-deposit PDA (`[b"pend-r4", leaf[..32], leaf[32..]]`, 136 B).
/// [0] version | [1..9] amount | [9..45] leaf | [45..77] depositor | [77] flag |
/// [80..112] relayer | [112..114] tx count | [114..122] charged | [122..130] fee budget.
/// Flag 1 means a relayer paid the pending and seen rent. Flag 0 is a deposit the depositor paid for.
pub const PENDING_BYTES:usize=136;
/// Permanent seen marker (`[b"seen-r4", leaf[..32], leaf[32..]]`, 33 B). Never closed:
/// op 53 is a no-op for the same payer after this exists, and a second payer is rejected.
/// [0] version | [1..33] payer. Rent stays in the account. A later upgrade can sweep it.
pub const SEEN_BYTES:usize=33;
/// Float PDA layout (64 B): version (1) | reserved u64 (promised, still here) | outstanding u64 (fronted out) | contributions u64 | pending op-51 amount u64 | unused (31).
/// Offsets differ from the SCALING.md sketch at [16..24]: byte 0 is the version, so the two counters occupy [1..17].
/// `contributions` counts lamports taken from public exits and from relayed deposits. Governance can move them after the timelock; no other key can.
pub const FLOAT_BYTES:usize=64;
const FLOAT_RESERVED_OFF:usize=1;
const FLOAT_OUTSTANDING_OFF:usize=9;
const FLOAT_CONTRIB_OFF:usize=17;
/// Lamports a scheduled op 51 will move. The config move slot holds kind, dest, and eta; it has no room for an amount.
const FLOAT_WITHDRAW_OFF:usize=25;
/// Config PDA layout v2 (256 B). Freeze 2 P2: byte 0 is the only layout version; every reader requires 2.
///   [0]      version: u8 (= CONFIG_VERSION, 2)
///   [1]      move_kind: u8 (0 none, 51 withdraw principal, 61 withdraw contributions, 62 migrate float)
///   [2..8]   reserved_head
///   [8..40]  governance_vault: [u8; 32] (governing vault PDA; signs CPI only on full human class-0 vote)
///   [40..48] float_target: u64 LE
///   [48..56] value_cap: u64 LE
///   [56..64] pending_value_cap: u64 LE (0 = none)
///   [64..72] pending_cap_eta: i64 LE (unix timestamp seconds; 0 = none)
///   [72]     suite_id: u8
///   [73]     min_queries: u8
///   [74..76] cache_slots: u16 LE
///   [76..84] pending_float_target: u64 LE (0 = none)
///   [84..92] pending_float_eta: i64 LE
///   [92]     pending_suite_id: u8
///   [93]     pending_min_queries: u8
///   [94..96] pending_cache_slots: u16 LE
///   [96..104] pending_suite_eta: i64 LE
///   [104..112] contrib: u64 LE (lamports taken from each public exit; 0 turns it off)
///   [112..120] pending_contrib: u64 LE
///   [120..128] pending_contrib_eta: i64 LE
///   [128..160] move_dest: [u8; 32]
///   [160..168] move_eta: i64 LE
///   [168..170] session_deadline: u16 LE (slots, [DEADLINE_MIN_SLOTS, DEADLINE_MAX_SLOTS]; snapshotted at session birth)
///   [170..172] pending_deadline: u16 LE (0 = none)
///   [172..180] pending_deadline_eta: i64 LE
///   [180]      paused: u8 (V7 entry pause: 1 after op 57, 0 after op 58; while nonzero: no deposit, top-up birth or top-up payment)
///   [181..213] fee_dest: [u8; 32] (V7 7.7: the wallet every fee goes to, set by op 66; zero = the Float, as before V7)
///   [213..245] reserved (V7 r3 pending_governance; V7 r4 op 67 zeroes it, nothing reads it)
///   [245..256] reserved (zero)
pub const CONFIG_BYTES:usize=256;
pub const CONFIG_VERSION:u8=2;
const DEADLINE_OFF:usize=168;
const PENDING_DEADLINE_OFF:usize=170;
const PENDING_DEADLINE_ETA_OFF:usize=172;
const CONFIG_RESERVED_OFF:usize=180;
/// V7 B2 (DESIGN-V7 3.2, owner 12-10 scope): entry-only pause, one byte in Config's formerly reserved bytes. A pool
/// initialized before V7 reads zero there: not paused. No migration. The governance vault pauses and unpauses at once;
/// no guardian, no expiry.
const PAUSED_OFF:usize=CONFIG_RESERVED_OFF;
/// V7 7.7 (owner 12-11 ~10:00, fees to the rent wallet): the fee wallet, in Config's formerly reserved bytes. A pool
/// initialized before V7 reads zero there: fees go to the Float as before. Only op 66 (governance) writes it.
pub const FEE_DEST_OFF:usize=PAUSED_OFF+1;
const _:()=assert!(FEE_DEST_OFF+32<=CONFIG_BYTES);
/// V7 r3 held op 67's pending offer here. V7 r4 (DESIGN-HANDOVER.md): no offer exists; op 67 zeroes these bytes.
pub const PENDING_GOV_OFF:usize=FEE_DEST_OFF+32;
const _:()=assert!(PENDING_GOV_OFF+32<=CONFIG_BYTES);
/// 0.01 SOL: above the rent minimum of a data-less account (890,880 lamports at today's 6,960 per byte; rent changes
/// under discussion lower it). Below this op 41 reads the Rent sysvar. Assumption: rent never rises 11x; if it did,
/// a wallet between the two would fail op 41 until anyone tops it up (nothing is lost).
const FEE_WALLET_SURE:u64=10_000_000;
const _:()=assert!(CONTRIB_OFF+8==PENDING_CONTRIB_OFF && MOVE_ETA_OFF+8==DEADLINE_OFF && DEADLINE_OFF+2==PENDING_DEADLINE_OFF
    && PENDING_DEADLINE_OFF+2==PENDING_DEADLINE_ETA_OFF && PENDING_DEADLINE_ETA_OFF+8==CONFIG_RESERVED_OFF && CONFIG_RESERVED_OFF<=CONFIG_BYTES);
/// Session deadline bounds (slots). 9,000 slots is about one hour, today's fixed value; 750 is about five minutes.
pub const DEADLINE_MIN_SLOTS:u16=750;
pub const DEADLINE_MAX_SLOTS:u16=9_000;
const CONTRIB_OFF:usize=104;
const PENDING_CONTRIB_OFF:usize=112;
const PENDING_CONTRIB_ETA_OFF:usize=120;
const MOVE_DEST_OFF:usize=128;
const MOVE_ETA_OFF:usize=160;
const MOVE_KIND_OFF:usize=1;
/// 48-hour timelock (seconds). A riskier value waits; a safer value applies now.
pub const CAP_TIMELOCK_SECS:i64=48*3600;
/// Security suite IDs (Config PDA [72..76]: suite_id u8 | min_queries u8 | cache_slots u16 LE).
/// Freeze 2 P1a: only the no-cache suites (cache_slots 0) exist. Every query carries full Merkle paths (op 23).
/// Ids 1 and 2 (the cached suites) are retired and refused.
pub const QUERIES_T128:u8=28;
pub const QUERIES_T192:u8=42;
pub const SUITE_T128_NC:u8=3;
pub const SUITE_T192_NC:u8=4;
pub const MAX_QUERIES:usize=42;
pub const RECEIPTS_BYTES:usize=MAX_QUERIES*32;
/// Receipts (42 x 32 = 1,344) | setup frame (12,928) | creation slot (u64 LE) | attached meta (168 B).
/// Meta layout starting at `META_OFF` (14,280):
///   [0]        attached: u8 (0 = phase 1 setup, 1 = phase 2 queries; input/progress/output closed)
///   [1]        suite_id: u8 (snapshotted from Config PDA at session creation)
///   [2]        min_queries: u8 (28 or 42, snapshotted from Config PDA)
///   [3]        pub_sign: u8 (0 = public exit, 1 = public top-up)
///   [4..40]    root: [u8; 36] (proof root admitted at session birth and copied here at full size)
///   [40..72]   nfhash: [u8; 32] (declared at session birth and copied here at full size; op 39 requires the proof's)
///   [72..104]  recipient: [u8; 32]
///   [104..106] cache_slots: u16 LE (2048 or 3072, snapshotted from Config PDA)
///   [106..114] pub_amount: u64 LE (lamports)
///   [114..150] c_out: [u8; 36] (output/change note commitment)
///   [150]      pin flag: 1 once the admitted proof root was copied into the field above
///   [151..159] float_held: u64 LE, this session's unspent reservation (copied out of bytes [0..8] at full size)
///   [159]      finalized: 1 once op 40 has accepted this session. Op 41 creates the global nullifier.
///   [160..168] charged_contrib: u64 LE, the contribution snapshotted at session birth (0 for a top-up or a private transfer)
/// Tail, `TAIL_BYTES` after the meta: the program's transaction count for this session (u16 LE), the late
/// flag (u8, `LATE_ATTACH_OFF`), five bytes of padding, then five u64s. One u64 per float-fronted role (0, 1, 2, 3, 4): the lamports this session was
/// fronted, not the account's later balance. Not part of the proof.
pub const META_BYTES:usize=168;
pub const TAIL_BYTES:usize=48;
/// u16 LE transaction count. Six padding bytes, then the fronted amounts.
pub const TX_COUNT_OFF:usize=META_OFF+META_BYTES;
/// 1 when the declared nullifier's tombstone already had status 2 at session birth (G14, G17): the note was paid
/// before this session existed, so a lost race returns no stake. 0 for a session born before the payout, whenever
/// it attaches. Decided by op 43 at birth, held in the header, copied here by `stamp`. Bit 0 of this byte.
/// r3 D1: bit 1 (`UNPAYABLE_BIT`) is set by op 41 when it found the bound recipient owned by this program.
/// V7 B2: bit 2 (`PAUSE_REFUSED_BIT`) is set by op 41 when the pool was paused at a top-up's payout. Final.
pub const LATE_ATTACH_OFF:usize=TX_COUNT_OFF+2;
pub const LATE_BIT:u8=1;
pub const UNPAYABLE_BIT:u8=2;
pub const PAUSE_REFUSED_BIT:u8=4;
/// Tail +3: cap bits, one per sealed cap tree (P1b; zero until then).
pub const CAP_BITS_OFF:usize=TX_COUNT_OFF+3;
/// Tail +4: query mode. 0 unset, 1 full path, 2 capped (P1b). Readers refuse any other value.
pub const MODE_OFF:usize=TX_COUNT_OFF+4;
/// Tail +5..+7: the session deadline in slots (u16 LE), Config's value at birth, copied here by `stamp`.
pub const DEADLINE_TAIL_OFF:usize=TX_COUNT_OFF+5;
/// Tail +7: session layout version, written by `stamp`. Readers refuse any other value.
pub const LAYOUT_OFF:usize=TX_COUNT_OFF+7;
pub const SESSION_LAYOUT:u8=2;
/// First byte of the five fronted amounts. Role `r` in `0..5` is `FRONTED_OFF + r*8`.
pub const FRONTED_OFF:usize=TX_COUNT_OFF+8;
const _:()=assert!(LATE_ATTACH_OFF+1==CAP_BITS_OFF && CAP_BITS_OFF+1==MODE_OFF && MODE_OFF+1==DEADLINE_TAIL_OFF
    && DEADLINE_TAIL_OFF+2==LAYOUT_OFF && LAYOUT_OFF+1==FRONTED_OFF && FRONTED_OFF+5*8==SESSION_BYTES);
/// While the session is still the first 10,240-byte chunk, its own fronted amount sits at the first byte past the header.
pub const PARTIAL_FRONTED:usize=HDR_END;
pub const SETUP_END:usize=RECEIPTS_BYTES+pool_stmt::streaming::SETUP_FRAME_BYTES;
pub const SLOT_END:usize=SETUP_END+8;
pub const META_OFF:usize=SLOT_END;
pub const SESSION_BYTES:usize=META_OFF+META_BYTES+TAIL_BYTES;
/// T21: the query buffer holds one framed query (u32 LE length || payload || zero padding); the largest packed query is 4,800 B.
pub const QUERY_FRAME:usize=4+4800;
/// P1b: the stake/query buffer also holds the five sealed cap trees, `8 + 5 * q * 32` bytes (6,728 at T192).
pub const STAKE_BYTES:usize=if QUERY_FRAME>8+5*MAX_QUERIES*32 {QUERY_FRAME} else {8+5*MAX_QUERIES*32};
/// Data length of each role; role 0 (input) is given by creator (<=12,800 B); role 4 (cache) is 8 + cache_slots*36.
const SIZES:[usize;6]=[0,16384,pool_stmt::streaming::SETUP_FRAME_BYTES,SESSION_BYTES,pool_stmt::streaming::CACHE_BYTES_T192,STAKE_BYTES];
const MAX_INPUT_BYTES:usize=12800;
/// The query buffer: funded by the payer, its rent is the payer's stake (returned after payout, forfeited on timeout).
const STAKE_ROLE:usize=5;
const SESSION_ROLE:usize=3;
/// Runtime cap on data growth per instruction (MAX_PERMITTED_DATA_INCREASE); bigger roles grow over several op-43 calls,
/// which the client puts in the same transaction as the creation.
const GROW:usize=10_240;
/// Default float contribution and the floor for a new pool. 0.0001 SOL.
/// A zero amount is a private transfer, not an exit. Top-ups (`pub_sign == 1`) are exempt.
/// The live floor is Config `contrib`. Governance may set it to 0. A raise waits 48 h.
pub const MIN_PUBLIC_EXIT:u64=100_000;
/// Hard maximum for `contrib`. 0.001 SOL. The instruction cannot set a higher value.
pub const MAX_CONTRIB_LAMPORTS:u64=1_000_000;
const SYSTEM:Address=Address::new_from_array([0;32]);
const ROLES:[&[u8];6]=[b"input",b"progress",b"output",b"session",b"cache",b"query"];

// Guard IDs (Custom(100 + id)):
// 1..=45: existing lifecycle, T20, and T21 guards.
// 46..=55: owner float & config governance guards.
const G_FLOAT_SHORT:u32=46;
const G_BAD_FLOAT:u32=47;
const G_BAD_CONFIG:u32=48;
const G_BAD_INIT:u32=49;
const G_BAD_TOPUP:u32=50;
const G_NOT_GOVERNANCE:u32=51;
/// Op 67 (V7 r4 simple): the third account is not a live layout-5 vault config of the vault program naming the new vault.
const G_GOV_DEST:u32=103;
/// The vault program (71ZhJnYa2V9BjyRaokmz98Nw6io5kpHQ4pUz9Lsy8bRK), the same on every cluster, and its layout-5
/// vault config (5,120 B; type 1 at [0], version 5 at [1], config bump [2], vault bump [3], id [32..64], vault [64..96];
/// the config is PDA([id]) and the vault PDA([config, "vault"]) of the vault program).
const VAULT_PROGRAM:Address=ad([0x59,0x4b,0x17,0x00,0x36,0xb5,0xe9,0xb0,0x5b,0x94,0xdf,0xc6,0xa0,0xe1,0xc0,0x0b,0x3f,0x9c,0x66,0x60,0xc2,0x40,0xcd,0x6b,0x3f,0x56,0x4a,0x69,0x9e,0x78,0x15,0xe2]);
const VAULT_CONFIG5_SPACE:usize=5120;
const G_BAD_GOV_DATA:u32=52;
const G_NO_PENDING_CAP:u32=53;
const G_TIMELOCK_ACTIVE:u32=54;
const G_FLOAT_WITHDRAW_FLOOR:u32=55;
const G_PHASE_ORDER:u32=56;
const G_BAD_SUITE:u32=57;
const G_BAD_PUB_AMOUNT:u32=58;
const G_TOPUP_RECIPIENT:u32=59;
const G_BAD_DEPOSIT:u32=60;
const G_BAD_NOTETREE:u32=61;
const G_VALUE_CAP:u32=62;
const G_TREE_FULL:u32=63;
/// 0.01 SOL. A 1-lamport deposit fills all 2^20 leaves for about 5.2 SOL of fees.
/// At this floor, filling the tree takes 10_485.76 SOL of capital, about 2000x that.
const MIN_DEPOSIT_LAMPORTS:u64=10_000_000;
const G_MIN_DEPOSIT:u32=66;
/// The proof root is not in the 256-root ring at session birth.
const G_UNKNOWN_ROOT:u32=64;
/// Public exit above zero and below the live contribution.
const G_BELOW_MIN_EXIT:u32=74;
/// Op 51 would spend contributed lamports. Only op 61, after the timelock, may.
const G_CONTRIB_LOCKED:u32=72;
/// Migrate or contribution withdrawal would take lamports an active session still has reserved.
const G_SESSIONS_ACTIVE:u32=73;
/// Contribution above `MAX_CONTRIB_LAMPORTS`.
const G_CONTRIB_CAP:u32=75;
/// Claimed commitment does not equal `commit_note(pre, transferred amount)`.
const G_DEPOSIT_BIND:u32=65;
/// Op 56 while this pending leaf can still be appended.
const G_REFUND_OPEN:u32=76;
/// A relayed exit cannot cover this suite's reimbursement ceiling plus the contribution.
const G_EXIT_COST:u32=78;
/// The proof's public fields, or a later grow, do not match the declaration stored at session birth.
const G_DECLARE:u32=80;
/// Op 45 before the deadline, and this is not a lost race. The payer may sign; a stranger may not.
const G_RECLAIM_EARLY:u32=81;
/// Op 42 before the session is attached, or with a nullifier hash other than the one it bound.
const G_CLOSE_UNBOUND:u32=82;
/// A relayed pending deposit was appended or refunded as if the depositor had paid the rent.
const G_DEPOSIT_RELAY:u32=79;
/// [77] of a pending deposit. 1: someone other than the depositor paid the rent.
const PEND_FLAG:usize=77;
const PEND_RELAYER:usize=80;
const PEND_TX:usize=112;
const PEND_CHARGED:usize=114;
const PEND_BUDGET:usize=122;
const PEND_FLAG_RELAYED:u8=1;
/// Op 53's signatures plus op 55's signature, plus one signature of headroom. The counter is
/// signature units, not transactions. Op 53 stores 2 (depositor and relayer, the only accounts
/// that can sign it). Op 55 refuses a total above this cap, so a landed append pays every unit.
const MAX_DEPOSIT_TX:u16=4;
/// Op 55 would count more signature units than `MAX_DEPOSIT_TX`. The crank resends with fewer signers.
const G_DEPOSIT_SIGS:u32=84;
/// Op 43 session: a[8] is not the nullifier PDA of the declared hash, so birth cannot read the tombstone (G17).
const G_BIRTH_NULLIFIER:u32=85;
/// Op 45 names a nullifier hash other than the one the session declared at birth (G19).
const G_RECLAIM_DECLARED:u32=86;
/// Op 63 deadline outside [DEADLINE_MIN_SLOTS, DEADLINE_MAX_SLOTS], at the proposal or at activation; or Config holds one.
const G_BAD_DEADLINE:u32=88;
/// A full session whose tail has an unknown layout version or query mode.
const G_SESSION_LAYOUT:u32=89;
/// P1b: op 46 writes the stake/query buffer after a cap tree was sealed (the sealed nodes live there).
const G_SEALED:u32=87;
/// P3a: a fee-only payout names an a[9] other than the float PDA.
const G_FEE_ONLY_ACCOUNT:u32=90;
/// P3a: a fee-only spend's amount is outside its range (P3a: exactly the fee).
const G_FEE_ONLY_RANGE:u32=91;
/// P3a: a spend that moves nothing (PJ-4): zero amount, or a zero top-up at fee 0.
const G_ZERO_SPEND:u32=92;
/// r3 D3: op 43 session birth declares a note that is already paid (status 2). Refused, not recorded as late.
const G_BORN_PAID:u32=93;
/// r3 A2: a relayed exit must leave the recipient at least the rent of an empty account after the fee and the
/// worst-case K, so the payout cannot fail on rent whatever the recipient's balance is by then.
const G_EXIT_RENT:u32=95;
/// V7 B2: op 53 admission or a top-up session birth (op 43, sign 1) while paused.
const G_PAUSED:u32=96;
/// V7 B2: op 41 on a session whose top-up payout a pause already refused (`PAUSE_REFUSED_BIT`). Final: op 45 returns
/// the stake.
const G_PAUSE_REFUSED:u32=97;
/// V7 7.7: the fee wallet passed is not Config's `fee_dest` (or one is passed while none is set, or none while one is).
/// Op 66: the new destination is this program, one of its singleton PDAs (pool, config, float, note tree), or the
/// instructions sysvar.
const G_FEE_DEST:u32=98;
/// V7 rollover: the append's last slot (capacity - 1) is written only when the next tree exists (standby_ready).
/// A plain error (reviewer HIGH-5 option B): nothing changes; op 65 opens the next tree, then the same call succeeds.
const G_NEXT_TREE_MISSING:u32=94;
/// V7 rollover: an append target (op 41 a[12], op 55's tree) is not the active tree, or the tree is sealed.
const G_NOT_ACTIVE_TREE:u32=99;
/// Op 65: the active tree is below 60% full or already has a standby, or the instruction is malformed.
const G_OPEN_TREE:u32=100;
/// Op 65: the new tree account is not PDA(active + 1), or not an empty System account, or not writable.
const G_BAD_NEW_TREE:u32=101;
/// One signature's base fee. Priority fees are the payer's choice and are not reimbursed.
const BASE_FEE_LAMPORTS:u64=5_000;
/// The payer's signature on its own op 42 after the payout. K pays it in advance.
const CLOSE_SIGS:u16=1;
/// Signature units of the retired cached suites. Kept only for the P0 formula pins.
#[cfg(test)]
const CAP_TX_T192:u16=384;
#[cfg(test)]
const CAP_TX_T128:u16=272;
/// Freeze 2 P1a full-path caps (signature units). Estimate: reviewer's 326-signature T192 full-path client plus about
/// 40%; re-measured at the P1a gate (BUILD-LOG). T128 likewise.
const CAP_TX_FULL_T192:u16=500; // P1a: localnet measured 345-352 signatures (6 relayed T192 withdrawals) plus about 40%
const CAP_TX_FULL_T128:u16=360;
/// Freeze 2 P1b capped caps (signature units), DESIGN 4.1: prototype measured 67 (T192) / 53 (T128) plus about 40%.
/// Freeze-2 localnet: 79-81 for 6 relayed T192 withdrawals including deliberate resends; Mollusk 71. T128 not measured.
const CAP_TX_CAPPED_T192:u16=96;
const CAP_TX_CAPPED_T128:u16=72;
/// Header while the session is still short of `SESSION_BYTES`. The first allocation is 10,240, so these fit.
/// [45] sign | [46..78] recipient | [78..86] amount | [86..94] charged | [94..96] tx count | [96..128] nfhash | [128] late
/// | [129..131] deadline (P2).
const HDR_SIGN:usize=45;
const HDR_RECIP:usize=46;
const HDR_AMOUNT:usize=78;
const HDR_CHARGED:usize=86;
const HDR_TX:usize=94;
const HDR_NF:usize=96;
const HDR_LATE:usize=128;
const HDR_DEADLINE:usize=129;
const HDR_END:usize=131;
const _:()=assert!(PARTIAL_FRONTED+8<=GROW && PARTIAL_FRONTED+8<=RECEIPTS_BYTES);
/// Op 43 session data: the 72-byte root prefix, then sign (1) || recipient (32) || amount (8) || nfhash (32). Not a fee field.
const SESSION_IX_BYTES:usize=145;
/// Instructions sysvar account meta is one flag byte plus the 32-byte address, packed.
const IX_ACCOUNT_LEN:usize=33;
const _:()=assert!(core::mem::size_of::<pinocchio::sysvars::instructions::IntrospectedInstructionAccount>()==IX_ACCOUNT_LEN);
/// Proof root is not the root copied from the pool when the session reached full size.
const G_ROOT_PIN:u32=67;
/// The session is past its deadline (`session_deadline`, Config's value at birth; default 9,000 slots, about one hour).
const G_PIN_EXPIRED:u32=68;
/// Op 41 before op 40. The session has not been marked finalized.
const G_NOT_FINALIZED:u32=69;
/// Init signer is not the program's upgrade authority. None (immutable) is rejected:
/// an authority-less program would make init permissionless again.
const G_NOT_UPGRADE_AUTH:u32=70;
/// `BPFLoaderUpgradeab1e11111111111111111111111`.
const LOADER_V3:Address=Address::new_from_array([2,168,246,145,78,136,161,176,226,16,21,62,247,99,174,43,0,194,185,61,22,193,36,210,192,83,122,16,4,128,0,0]);

fn check(id:u32,ok:bool)->ProgramResult {if !ok {Err(ProgramError::Custom(100+id))} else {Ok(())}}
#[inline(never)]
fn pda(pid:&Address,payer:&Address,digest:&[u8],role:&[u8])->Address {
    Address::find_program_address(&[b"r4",payer.as_ref(),digest,role],pid).0
}
/// V7 7.6 (reviewer HIGH-7): the program id and the four singleton PDAs (pool, note tree 0, config, float) with their
/// bumps, compiled per cluster instead of searched at run time (a search is at least one `create_program_address`,
/// about 1,500 CU, and the localnet test id needs 7 tries for config). Every check still compares the account's
/// address with these; `process` refuses any program id but `program` (G_WRONG_PROGRAM), so an ELF loaded at another
/// address fails closed. `v7_pda_tests` re-derives every table with `find_program_address`.
pub struct Singletons {pub program:Address,pub pool:(Address,u8),pub notetree:(Address,u8),pub config:(Address,u8),pub float:(Address,u8)}
const fn ad(b:[u8;32])->Address {Address::new_from_array(b)}
/// Localnet: the test id [0x9e; 32] (BgBhcaac...), as `pool_stmt::POOL_PROGRAM_ID` and the harness.
#[allow(dead_code)]
pub const LOCALNET_PDAS:Singletons=Singletons {
    program:ad([0x9e;32]),
    pool:(ad([38,19,125,216,205,157,250,117,101,140,92,38,82,109,128,221,51,107,24,130,204,229,81,26,189,121,215,1,204,90,62,158]),255),
    notetree:(ad([24,136,154,225,27,24,144,136,43,105,107,176,140,8,12,33,43,25,4,19,110,87,32,155,182,141,223,147,77,50,158,12]),255),
    config:(ad([225,237,98,35,73,19,58,82,40,13,244,100,136,88,76,17,165,135,129,167,120,77,194,82,69,138,77,144,224,63,123,31]),249),
    float:(ad([241,123,5,150,208,94,52,75,79,236,86,248,136,54,229,146,209,154,7,110,178,84,45,73,170,60,101,233,14,195,187,194]),254),
};
/// Devnet: the V7 devnet pool program 9wbM1GeY... (freeze-gate PID_DEVNET_HEX; decision 4c: gov vault H4mX..., 6qWSt retired).
#[allow(dead_code)]
pub const DEVNET_PDAS:Singletons=Singletons {
    program:ad([0x84,0xd9,0xb1,0x69,0x3a,0x6b,0x92,0xc5,0x39,0xbd,0x72,0x5d,0xc8,0xe7,0x68,0xf5,0x3f,0xa8,0x6d,0x3a,0x8e,0x53,0x92,0x91,0xf4,0xa3,0x7c,0xe0,0xeb,0x60,0x71,0xf5]),
    pool:(ad([250,181,186,123,210,2,187,209,233,26,61,81,140,182,31,205,135,43,240,177,142,151,195,119,179,160,55,88,157,122,253,170]),250),
    notetree:(ad([146,95,187,169,137,114,15,13,235,120,233,191,179,25,247,58,162,78,103,89,58,189,79,63,220,86,109,138,118,80,224,75]),255),
    config:(ad([190,224,70,230,130,48,63,195,84,25,49,138,137,33,100,209,230,78,12,122,133,228,133,138,226,9,230,174,90,86,218,22]),255),
    float:(ad([199,176,134,96,191,113,81,5,13,210,10,17,9,240,177,120,218,34,0,221,60,47,211,252,134,83,219,127,185,243,6,40]),255),
};
/// Mainnet-beta: the mainnet pool program 2v5Bpm3w... (freeze-gate PID_MAINNET_HEX; ground for bump 255).
#[allow(dead_code)]
pub const MAINNET_PDAS:Singletons=Singletons {
    program:ad([0x1c,0x74,0x34,0x20,0xab,0x9c,0x49,0x16,0xcd,0x37,0xab,0x6f,0xf2,0x52,0x79,0x35,0x21,0x99,0xe3,0xb7,0x9a,0xe5,0x1c,0x29,0x4e,0xd6,0xa1,0xfc,0xa6,0xc6,0xdf,0x29]),
    pool:(ad([101,61,99,130,27,214,21,115,177,0,131,200,176,127,48,2,40,16,114,224,234,106,252,152,136,66,190,133,245,197,169,194]),255),
    notetree:(ad([132,191,109,229,11,146,206,41,180,248,137,215,106,75,45,4,242,42,134,96,56,134,228,227,74,113,102,110,176,215,114,252]),255),
    config:(ad([81,78,158,38,88,31,176,236,242,192,60,250,10,239,89,196,203,66,107,22,31,18,153,217,57,70,91,209,42,43,192,157]),255),
    float:(ad([208,220,101,235,87,213,176,40,218,91,21,170,162,2,31,236,65,231,240,109,169,3,164,189,174,207,51,129,18,243,240,18]),255),
};
/// Devnet rollover rehearsal (r29 I-3): GQzAgMafmtCNGhvEUsyazF13ZmKXK4aqtmyCBKWtGzjP, a devnet-only test program id.
/// Used only by a `cluster-devnet` + `rehearsal` build; the production devnet build keeps DEVNET_PDAS (9wbM1GeY...).
#[allow(dead_code)]
pub const REHEARSAL_DEVNET_PDAS:Singletons=Singletons {
    program:ad([229,4,77,33,110,183,193,170,1,148,223,70,63,240,66,183,216,35,200,229,171,10,9,72,247,74,196,58,199,59,168,198]),
    pool:(ad([190,249,9,236,144,250,117,45,21,181,9,247,20,217,61,95,64,93,241,6,253,2,228,83,61,206,157,90,87,29,159,85]),255),
    notetree:(ad([0,225,221,172,66,137,4,13,255,150,151,91,137,1,83,128,98,81,41,61,111,32,42,24,93,182,140,240,239,168,192,15]),254),
    config:(ad([109,39,112,144,104,107,29,235,108,137,171,106,108,249,91,49,238,171,4,152,174,206,46,132,224,148,53,50,19,212,227,166]),253),
    float:(ad([21,3,128,133,49,228,91,83,208,68,80,245,155,252,44,242,148,161,83,139,155,236,17,13,58,6,88,202,228,206,168,119]),254),
};
#[cfg(feature="cluster-localnet")]
pub const PDAS:Singletons=LOCALNET_PDAS;
#[cfg(all(feature="cluster-devnet",not(feature="rehearsal")))]
pub const PDAS:Singletons=DEVNET_PDAS;
#[cfg(all(feature="cluster-devnet",feature="rehearsal"))]
pub const PDAS:Singletons=REHEARSAL_DEVNET_PDAS;
#[cfg(feature="cluster-mainnet-beta")]
pub const PDAS:Singletons=MAINNET_PDAS;
/// Any lifecycle op on a program id other than the compiled one.
const G_WRONG_PROGRAM:u32=102;
#[inline(always)]
fn float_pda(_pid:&Address)->(Address,u8) {PDAS.float}
#[inline(always)]
fn config_pda(_pid:&Address)->(Address,u8) {PDAS.config}
#[inline(always)]
fn pool_pda(_pid:&Address)->(Address,u8) {PDAS.pool}
#[inline(always)]
fn notetree_pda(_pid:&Address)->(Address,u8) {PDAS.notetree}
fn pending_pda(pid:&Address,leaf:&[u8;36])->(Address,u8) {
    Address::find_program_address(&[b"pend-r4",&leaf[..32],&leaf[32..36]],pid)
}
fn seen_pda(pid:&Address,leaf:&[u8;36])->(Address,u8) {
    Address::find_program_address(&[b"seen-r4",&leaf[..32],&leaf[32..36]],pid)
}
fn create_seen(pid:&Address,funder:&AccountView,recorded:&[u8],seen:&AccountView,leaf:&[u8;36],bump:u8)->ProgramResult {
    let short=Rent::get()?.try_minimum_balance(SEEN_BYTES)?.saturating_sub(seen.lamports());
    if short>0 {cpi_transfer(funder,seen,short)?;}
    let b=[bump];
    let seeds=[Seed::from(b"seen-r4".as_slice()),Seed::from(&leaf[..32]),Seed::from(&leaf[32..36]),Seed::from(b.as_slice())];
    alloc_and_assign(pid,seen,SEEN_BYTES as u64,&seeds)?;
    let mut d=seen.try_borrow_mut()?;
    d[0]=ACCOUNT_VERSION;
    d[1..33].copy_from_slice(recorded);
    Ok(())
}
/// ProgramData header (bincode, 45 B when the authority is Some): disc u32 = 3, slot u64, option u8 = 1, authority 32.
fn require_upgrade_authority(pid:&Address,payer:&AccountView,programdata:&AccountView)->ProgramResult {
    let (expect,_)=Address::find_program_address(&[pid.as_ref()],&LOADER_V3);
    let d=programdata.try_borrow()?;
    let ok=programdata.address()==&expect
        && unsafe {programdata.owner()}==&LOADER_V3
        && d.len()>=45
        && rd_u32(&d,0)==3
        && d[12]==1
        && &d[13..45]==payer.address().as_ref();
    check(G_NOT_UPGRADE_AUTH,ok)
}
#[inline(never)]
fn hash(bytes:&[u8])->[u8;32] {pool_stmt::SolSha256.hash_iter(bytes.iter().copied())}

fn rd_u16(b:&[u8],o:usize)->u16 {u16::from_le_bytes([b[o],b[o+1]])}
fn wr_u16(b:&mut [u8],o:usize,v:u16) {b[o..o+2].copy_from_slice(&v.to_le_bytes());}
fn rd_u32(b:&[u8],o:usize)->u32 {u32::from_le_bytes([b[o],b[o+1],b[o+2],b[o+3]])}
fn wr_u32(b:&mut [u8],o:usize,v:u32) {b[o..o+4].copy_from_slice(&v.to_le_bytes());}
fn rd_u64(b:&[u8],o:usize)->u64 {u64::from_le_bytes(b[o..o+8].try_into().unwrap())}
fn wr_u64(b:&mut [u8],o:usize,v:u64) {b[o..o+8].copy_from_slice(&v.to_le_bytes());}
fn rd_i64(b:&[u8],o:usize)->i64 {i64::from_le_bytes(b[o..o+8].try_into().unwrap())}
fn wr_i64(b:&mut [u8],o:usize,v:i64) {b[o..o+8].copy_from_slice(&v.to_le_bytes());}
pub fn session_slots(s:&[u8])->u16 {rd_u16(s,META_OFF+104)}
pub fn valid_suite(suite_id:u8,min_queries:u8,cache_slots:u16)->bool {
    (suite_id==SUITE_T128_NC && min_queries==QUERIES_T128 && cache_slots==0)
        || (suite_id==SUITE_T192_NC && min_queries==QUERIES_T192 && cache_slots==0)
}

#[inline(never)]
fn cpi_transfer(from:&AccountView,to:&AccountView,lamports:u64)->ProgramResult {
    pinocchio_system::instructions::Transfer{from,to,lamports}.invoke()
}
#[inline(never)]
fn alloc_and_assign(pid:&Address,acc:&AccountView,space:u64,seeds:&[Seed])->ProgramResult {
    pinocchio_system::instructions::Allocate{account:acc,space}.invoke_signed(&[Signer::from(seeds)])?;
    pinocchio_system::instructions::Assign{account:acc,owner:pid}.invoke_signed(&[Signer::from(seeds)])
}
#[inline(never)]
fn check_float(pid:&Address,acc:&AccountView,writable:bool)->ProgramResult {
    let (key,_)=float_pda(pid);
    check(G_BAD_FLOAT,acc.address()==&key && unsafe {acc.owner()}==pid && acc.data_len()==FLOAT_BYTES && (!writable || acc.is_writable()))?;
    let d=acc.try_borrow()?;
    check(G_BAD_FLOAT,d[0]==ACCOUNT_VERSION)
}
#[inline(never)]
fn check_config(pid:&Address,acc:&AccountView,writable:bool)->ProgramResult {
    let (key,_)=config_pda(pid);
    check(G_BAD_CONFIG,acc.address()==&key && unsafe {acc.owner()}==pid && acc.data_len()==CONFIG_BYTES && (!writable || acc.is_writable()))?;
    let d=acc.try_borrow()?;
    check(G_BAD_CONFIG,d[0]==CONFIG_VERSION)
}
#[inline(never)]
fn check_notetree(pid:&Address,acc:&AccountView,writable:bool)->ProgramResult {
    let (key,_)=notetree_pda(pid);
    check(G_BAD_NOTETREE,acc.address()==&key && unsafe {acc.owner()}==pid && acc.data_len()==NOTETREE_BYTES && (!writable || acc.is_writable()))?;
    let d=acc.try_borrow()?;
    check(G_BAD_NOTETREE,d[0]==ACCOUNT_VERSION && d[1]==pool_stmt::notetree::TREE_DEPTH as u8 && rd_u16(&d,2) as usize==ROOT_RING_LEN)
}
/// V7 rollover: a tree's capacity, the header value or TREE_CAPACITY when it reads zero.
fn tree_cap(nt:&[u8])->u32 {let c=rd_u32(nt,NT_CAP_OFF);if c==0 {pool_stmt::notetree::TREE_CAPACITY} else {c}}
/// V7 rollover: any valid tree (tree 0, or one op 65 opened). Program-owned, right size and header, and at the
/// address of the id in its own header: tree 0 at the legacy PDA (stored bump 0); tree k >= 1 at
/// [b"notetree-r4", k LE] with the stored bump, by `create_program_address` (no search). Returns that id.
/// One header check and one address check, as `check_notetree` had (op 41's D0 budget).
#[inline(always)]
fn check_tree(pid:&Address,acc:&AccountView,writable:bool)->Result<u32,ProgramError> {
    check(G_BAD_NOTETREE,unsafe {acc.owner()}==pid && acc.data_len()==NOTETREE_BYTES && (!writable || acc.is_writable()))?;
    let d=acc.try_borrow()?;
    let id=rd_u32(&d,NT_ID_OFF);
    let bump=d[NT_BUMP_OFF];
    check(G_BAD_NOTETREE,d[0]==ACCOUNT_VERSION && d[1]==pool_stmt::notetree::TREE_DEPTH as u8 && rd_u16(&d,2) as usize==ROOT_RING_LEN && d[NT_SUITE_OFF]==0 && if id==0 {
        bump==0 && acc.address()==&notetree_pda(pid).0
    } else {
        let k=id.to_le_bytes();
        Address::create_program_address(&[b"notetree-r4",&k,&[bump]],pid).is_ok_and(|x|acc.address()==&x)
    })?;
    Ok(id)
}
/// The 60% rule (owner): op 65 may open the next tree once 5 * next >= 3 * capacity, and only while none exists.
fn may_open(next:u32,cap:u32,standby:u8)->bool {standby==0 && 5*(next as u64)>=3*(cap as u64)}
/// Op 56 (V7 rollover, reviewer HIGH-4): a pending deposit may be refunded only while the next append is impossible:
/// the active tree is at its last slot and the next tree does not exist yet.
fn refund_open(next:u32,cap:u32,standby:u8)->bool {standby==0 && next.checked_add(1)==Some(cap)}
#[inline(never)]
fn notetree_contains_root(nt:&[u8],root:&[u8;36])->bool {
    let ring_len=ROOT_RING_LEN;
    let head=rd_u32(nt,8) as usize;
    let count=rd_u32(nt,12) as usize;
    let n=count.min(ring_len);
    for i in 0..n {
        let slot=(head+ring_len-i)%ring_len;
        let off=RING_OFF+slot*36;
        if &nt[off..off+36]==root {return true;}
    }
    false
}
#[inline(never)]
fn notetree_append(nt:&mut [u8],pool_data:&mut [u8],cm:&[u8;36])->ProgramResult {
    let next_index=rd_u32(nt,4);
    let cap=tree_cap(nt);
    let st=nt[NT_STATE_OFF];
    // One branch on the common path (op 41's D0 budget); cap >= 1, so cap - 1 cannot wrap.
    if st!=0 || next_index>=cap-1 {
        // V7 rollover: a sealed tree takes no append, so its ring never moves (old notes stay spendable forever).
        check(G_NOT_ACTIVE_TREE,st==0)?;
        check(G_TREE_FULL,next_index<cap)?;
        // Nobody stuck (7.8): the last slot is written only when the next tree exists, so the seal below always has
        // a tree to move to. Without one this fails and changes nothing; op 65 (permissionless) opens it.
        check(G_NEXT_TREE_MISSING,nt[NT_STANDBY_OFF]==1)?;
    }
    let mut frontier=[[0u8;36];pool_stmt::notetree::TREE_DEPTH];
    for i in 0..pool_stmt::notetree::TREE_DEPTH {
        let off=FRONTIER_OFF+i*36;
        frontier[i].copy_from_slice(&nt[off..off+36]);
    }
    let new_root=pool_stmt::notetree::frontier_append(&mut frontier,next_index,cm)
        .ok_or(ProgramError::Custom(100+G_BAD_DEPOSIT))?;
    for i in 0..pool_stmt::notetree::TREE_DEPTH {
        let off=FRONTIER_OFF+i*36;
        nt[off..off+36].copy_from_slice(&frontier[i]);
    }
    let new_head=(rd_u32(nt,8)+1)%(ROOT_RING_LEN as u32);
    let new_next=next_index+1;
    let new_count=rd_u32(nt,12).saturating_add(1);
    wr_u32(nt,4,new_next);
    wr_u32(nt,8,new_head);
    wr_u32(nt,12,new_count);
    let roff=RING_OFF+(new_head as usize)*36;
    nt[roff..roff+36].copy_from_slice(&new_root);
    pool_data[4..40].copy_from_slice(&new_root);
    pool_data[48..84].copy_from_slice(cm);
    // V7 rollover: note_count counts appends over all trees (equal to tree 0's next_index until the first seal).
    // 2^64 appends cannot happen (each costs a transaction), so the add cannot wrap.
    let count=rd_u64(pool_data,84).wrapping_add(1);
    wr_u64(pool_data,84,count);
    if new_next==cap {
        // Seal and move on, in the same instruction (a failed one rolls back both): the standby becomes active.
        nt[NT_STATE_OFF]=NT_SEALED_FULL;
        wr_u64(nt,NT_SEALED_SLOT_OFF,Clock::get()?.slot);
        let id=rd_u32(nt,NT_ID_OFF);
        wr_u32(pool_data,POOL_ACTIVE_OFF,id.checked_add(1).ok_or(OVF)?);
    }
    Ok(())
}
#[inline(never)]
fn check_value_cap(pool:&AccountView,cfg:&AccountView,add_amount:u64)->ProgramResult {
    let value_cap={let c=cfg.try_borrow()?;rd_u64(&c,48)};
    let tracked={let p=pool.try_borrow()?;rd_u64(&p,POOL_TRACKED_OFF)};
    let after=tracked.checked_add(add_amount).ok_or(ProgramError::ArithmeticOverflow)?;
    check(G_VALUE_CAP,after<=value_cap)
}
fn credit_tracked(pool:&AccountView,amount:u64)->ProgramResult {
    let mut p=pool.try_borrow_mut()?;
    let t=rd_u64(&p,POOL_TRACKED_OFF);
    wr_u64(&mut p,POOL_TRACKED_OFF,t.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?);
    Ok(())
}
fn debit_tracked(pool:&AccountView,amount:u64)->ProgramResult {
    let mut p=pool.try_borrow_mut()?;
    let t=rd_u64(&p,POOL_TRACKED_OFF);
    wr_u64(&mut p,POOL_TRACKED_OFF,t.checked_sub(amount).ok_or(ProgramError::ArithmeticOverflow)?);
    Ok(())
}
/// Lamports sitting on the pool that no deposit, top-up, exit, or refund explains.
fn pool_surplus(lamports:u64,rent:u64,tracked:u64)->u64 {lamports.saturating_sub(rent.saturating_add(tracked))}
#[inline(never)]
fn check_governance(cfg:&[u8],gov:&AccountView)->ProgramResult {
    check(G_NOT_GOVERNANCE,gov.is_signer() && gov.address().as_ref()==&cfg[8..40])
}
/// Paused while the byte is nonzero (only 0 and 1 are ever written; anything else counts as paused, failing closed).
fn paused(cfg:&[u8])->bool {cfg[PAUSED_OFF]!=0}
/// The entry door. Only op 53's admission and a top-up session birth call this; no exit path does. (A top-up payout
/// reads `paused` directly and records the refusal; see op 41.)
#[inline(never)]
fn check_entry_open(cfg:&AccountView)->ProgramResult {
    let c=cfg.try_borrow()?;
    check(G_PAUSED,!paused(&c))
}
/// P3a (DESIGN 3.3): what a spend is. Sign 1 is a top-up; a proof naming the float PDA is fee-only (F1);
/// naming the session payer is a direct exit; anything else is relayed.
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
enum Kind {TopUp,DirectExit,RelayedExit,FeeOnly}
fn classify(sign:u8,recipient:&[u8],payer:&[u8],float:&[u8])->Kind {
    if sign==1 {Kind::TopUp} else if recipient==float {Kind::FeeOnly} else if recipient==payer {Kind::DirectExit} else {Kind::RelayedExit}
}
/// Attach and payout re-check (birth ran `birth_ok`): no spend is free (PJ-4), and an exit pays at least the fee.
fn require_payable(kind:Kind,amount:u64,charged:u64)->ProgramResult {
    if kind==Kind::TopUp {return check(G_ZERO_SPEND,amount.checked_add(charged).ok_or(OVF)?>0);}
    check(G_ZERO_SPEND,amount>0)?;
    check(G_BELOW_MIN_EXIT,amount>=charged)
}
/// The note reimburses the session payer only when someone else receives the public exit.
fn relayed_exit(kind:Kind)->bool {kind==Kind::RelayedExit}
/// Signature cap for a session's suite and query mode (tail +4). One function for birth and payout.
/// Mode 0 (unset) and 1 (full path) use the full-path cap. Any other suite or mode gets 0, so K covers only rent.
fn tx_cap(suite_id:u8,mode:u8)->u16 {
    match (suite_id,mode) {
        (SUITE_T192_NC,0|1)=>CAP_TX_FULL_T192,
        (SUITE_T128_NC,0|1)=>CAP_TX_FULL_T128,
        (SUITE_T192_NC,2)=>CAP_TX_CAPPED_T192,
        (SUITE_T128_NC,2)=>CAP_TX_CAPPED_T128,
        _=>0,
    }
}
/// The instructions sysvar is an account, not a cached sysvar. `sol_get_sysvar` cannot see it.
fn ix_sysvar<'a>(a:&'a [AccountView])->Result<pinocchio::account::Ref<'a,[u8]>,ProgramError> {
    for acc in a {
        if acc.address()==&pinocchio::sysvars::instructions::INSTRUCTIONS_ID {return acc.try_borrow();}
    }
    Err(ProgramError::UnsupportedSysvar)
}
fn trailing_ix_sysvar(a:&[AccountView])->bool {
    match a.last() {
        Some(x)=>x.address()==&pinocchio::sysvars::instructions::INSTRUCTIONS_ID,
        None=>false,
    }
}
/// The old account count, or one trailing instructions-sysvar account.
fn account_len(a:&[AccountView],n:usize)->bool {a.len()==n || (a.len()==n+1 && trailing_ix_sysvar(a))}
/// `Ok(Some(index))` of an earlier instruction of this program. `Ok(None)` when this instruction is the first.
fn earlier_program_ix(data:&[u8],pid:&Address)->Result<Option<usize>,ProgramError> {
    if data.len()<4 {return Err(ProgramError::InvalidInstructionData);}
    let num=u16::from_le_bytes([data[0],data[1]]) as usize;
    let cur=u16::from_le_bytes([data[data.len()-2],data[data.len()-1]]) as usize;
    if cur>num || 2+num*2+2>data.len() {return Err(ProgramError::InvalidInstructionData);}
    for i in 0..cur {
        let at=2+i*2;
        let off=u16::from_le_bytes([data[at],data[at+1]]) as usize;
        if off+2>data.len() {return Err(ProgramError::InvalidInstructionData);}
        let nacc=u16::from_le_bytes([data[off],data[off+1]]) as usize;
        let id_at=off+2+nacc*IX_ACCOUNT_LEN;
        if id_at+32>data.len() {return Err(ProgramError::InvalidInstructionData);}
        if &data[id_at..id_at+32]==pid.as_ref() {return Ok(Some(i));}
    }
    Ok(None)
}
fn earlier_is_stake_create(data:&[u8],index:usize)->Result<bool,ProgramError> {
    let at=2+index*2;
    if at+2>data.len() {return Err(ProgramError::InvalidInstructionData);}
    let off=u16::from_le_bytes([data[at],data[at+1]]) as usize;
    if off+2>data.len() {return Err(ProgramError::InvalidInstructionData);}
    let nacc=u16::from_le_bytes([data[off],data[off+1]]) as usize;
    let data_len_at=off+2+nacc*IX_ACCOUNT_LEN+32;
    if data_len_at+2>data.len() {return Err(ProgramError::InvalidInstructionData);}
    let data_len=u16::from_le_bytes([data[data_len_at],data[data_len_at+1]]) as usize;
    if data_len<34 {return Ok(false);}
    let head=data_len_at+2;
    if head+34>data.len() {return Err(ProgramError::InvalidInstructionData);}
    Ok(data[head]==43 && data[head+33]==STAKE_ROLE as u8)
}
/// Freeze 2 P4 PG-1: an instruction below top level (a CPI) counts no signatures. A wrapper program
/// can then only lower K, never raise it. Off-chain unit builds have no call stack and count as top level.
#[inline(always)]
fn below_top()->bool {
    #[cfg(target_os="solana")]
    {(unsafe {pinocchio::syscalls::sol_get_stack_height()})>1}
    #[cfg(not(target_os="solana"))]
    {false}
}
/// Count this transaction's signatures once. Birth itself writes the first value and does not call this.
/// A missing instructions account fails. It does not increment.
pub fn note_tx(pid:&Address,session:&AccountView,a:&[AccountView])->ProgramResult {
    let sigs={
        let sys=ix_sysvar(a)?;
        if below_top() {return Ok(());}
        if earlier_program_ix(&sys,pid)?.is_some() {return Ok(());}
        tx_signer_count(&sys)?
    };
    let mut d=session.try_borrow_mut()?;
    let off=if d.len()>=SESSION_BYTES {TX_COUNT_OFF} else {HDR_TX};
    if d.len()<off+2 {return Ok(());}
    let n=rd_u16(&d,off);
    wr_u16(&mut d,off,n.saturating_add(sigs));
    Ok(())
}
/// Seen-account rent plus 5,000 lamports times the capped signature count.
fn deposit_k(seen_rent:u64,txc:u16)->Result<u64,ProgramError> {
    seen_rent.checked_add(BASE_FEE_LAMPORTS.checked_mul(u64::from(txc.min(MAX_DEPOSIT_TX))).ok_or(ProgramError::ArithmeticOverflow)?).ok_or(ProgramError::ArithmeticOverflow)
}
// ---- Freeze 2 P2: deadline rules as pure functions, pinned by `p2_tests`.
fn deadline_valid(d:u16)->bool {(DEADLINE_MIN_SLOTS..=DEADLINE_MAX_SLOTS).contains(&d)}
/// A session is live through slot `created + d` and expired from `created + d + 1`.
fn deadline_ok(now:u64,created:u64,d:u16)->bool {now<=created.saturating_add(u64::from(d))}
/// Op 63 state change. Both directions wait 48 h; bounds are checked at the proposal and again at activation.
/// (current, pending, eta) -> (current, pending, eta). Action 0 schedules (replacing any pending), 1 activates, 2 cancels.
fn deadline_change(action:u8,cur:u16,pending:u16,eta:i64,new:u16,now:i64)->Result<(u16,u16,i64),ProgramError> {
    match action {
        0=>{check(G_BAD_DEADLINE,deadline_valid(new))?;Ok((cur,new,now.checked_add(CAP_TIMELOCK_SECS).ok_or(OVF)?))}
        1=>{
            check(G_NO_PENDING_CAP,pending!=0 && eta>0 && new==pending)?;
            check(G_TIMELOCK_ACTIVE,now>=eta)?;
            check(G_BAD_DEADLINE,deadline_valid(pending))?;
            Ok((pending,0,0))
        }
        2=>Ok((cur,0,0)),
        _=>Err(ProgramError::Custom(100+G_BAD_GOV_DATA)),
    }
}
/// The deadline of a full session. Fails closed on an unknown layout version or query mode.
fn session_deadline(s:&[u8])->Result<u16,ProgramError> {
    check(G_SESSION_LAYOUT,s.len()==SESSION_BYTES && s[LAYOUT_OFF]==SESSION_LAYOUT && s[MODE_OFF]<=2)?;
    Ok(rd_u16(s,DEADLINE_TAIL_OFF))
}
// ---- Item 62 (Freeze 2, P0): today's money math as pure functions, pinned by `p0_tests` at the end of this file.
const OVF:ProgramError=ProgramError::ArithmeticOverflow;
/// P3a: fee snapshotted at session birth. Every note action pays Config `contrib` once (DESIGN 3.1).
fn charged(_kind:Kind,contrib:u64)->u64 {contrib}
/// Rent plus 5,000 lamports per signature.
fn rent_plus_sigs(rent:u64,sigs:u16)->Result<u64,ProgramError> {
    rent.checked_add(BASE_FEE_LAMPORTS.checked_mul(u64::from(sigs)).ok_or(OVF)?).ok_or(OVF)
}
/// A relayed exit must cover K plus the fee. Overflow is an error, not a refusal.
fn covers_k(amount:u64,k:u64,charged:u64)->Result<bool,ProgramError> {Ok(amount>=k.checked_add(charged).ok_or(OVF)?)}
/// P3a op 43 session rule (DESIGN 3.3 `birth_ok`). `kmax` is the worst-case K of a relayed session.
fn birth_ok(kind:Kind,amount:u64,charged:u64,kmax:u64,rent0:u64,recipient:&[u8],payer:&[u8])->ProgramResult {
    match kind {
        // L7: a top-up's recipient is the payer, checked at birth too.
        Kind::TopUp=>{check(G_TOPUP_RECIPIENT,recipient==payer)?;require_payable(kind,amount,charged)}
        Kind::DirectExit=>require_payable(kind,amount,charged),
        Kind::RelayedExit=>{
            check(G_ZERO_SPEND,amount>0)?;check(G_EXIT_COST,covers_k(amount,kmax,charged)?)?;
            check(G_EXIT_RENT,covers_k(amount,kmax.checked_add(rent0).ok_or(OVF)?,charged)?)
        }
        Kind::FeeOnly=>{check(G_ZERO_SPEND,amount>0)?;check(G_FEE_ONLY_RANGE,fee_only_range(amount,charged,kmax)?)}
    }
}
/// P3b: a fee-only spend pays the fee plus at most the relayer's worst-case K (`charged..=charged+kmax`).
/// `amount == charged` is the direct case (no K); anything above it is relayed.
fn fee_only_range(amount:u64,charged:u64,kmax:u64)->Result<bool,ProgramError> {
    Ok(amount>=charged && amount<=charged.checked_add(kmax).ok_or(OVF)?)
}
/// P3b: a relayed birth (recipient other than the payer, or fee-only with room for K) is capped (mode 2).
fn born_relayed(kind:Kind,amount:u64,charged:u64)->bool {
    relayed_exit(kind) || (kind==Kind::FeeOnly && amount>charged)
}
/// P3a op 41 split (DESIGN 3.3 table). Every row conserves lamports; tracked moves by pool_in - pool_out.
#[derive(Clone,Copy,PartialEq,Eq,Debug,Default)]
struct Split {to_recipient:u64,to_payer:u64,to_float:u64,pool_out:u64,pool_in:u64,payer_out:u64}
fn split(kind:Kind,amount:u64,charged:u64,k:u64)->Result<Split,ProgramError> {
    Ok(match kind {
        Kind::TopUp=>Split {pool_in:amount,payer_out:amount.checked_add(charged).ok_or(OVF)?,to_float:charged,..Split::default()},
        Kind::DirectExit=>Split {pool_out:amount,to_recipient:payout_to_recipient(amount,charged,0)?,to_float:charged,..Split::default()},
        Kind::RelayedExit=>Split {pool_out:amount,to_recipient:payout_to_recipient(amount,charged,k)?,to_payer:k,to_float:charged,..Split::default()},
        Kind::FeeOnly=>{
            let room=amount.checked_sub(charged).ok_or(OVF)?;
            let to_payer=k.min(room);
            Split {pool_out:amount,to_payer,to_float:amount-to_payer,..Split::default()}
        }
    })
}
/// Op 41 K: the fronted rent plus the signatures counted so far and the close, at most `cap`.
fn payout_k(funded:u64,txc:u16,cap:u16)->Result<u64,ProgramError> {rent_plus_sigs(funded,txc.saturating_add(CLOSE_SIGS).min(cap))}
/// Op 41 public exit: what the recipient gets out of `amount` after the fee and K.
fn payout_to_recipient(amount:u64,charged:u64,k:u64)->Result<u64,ProgramError> {amount.checked_sub(charged).ok_or(OVF)?.checked_sub(k).ok_or(OVF)}
/// Op 55 relayed split of the escrowed budget: (K to the relayer, fee to the float, refund to the depositor).
fn append_split(budget:u64,charged:u64,k:u64)->Result<(u64,u64,u64),ProgramError> {
    check(G_DEPOSIT_RELAY,k<=budget)?;
    Ok((k,charged,budget.checked_sub(k).ok_or(OVF)?))
}
/// Op 56 relayed refund of fee plus budget: (back to the depositor, to the relayer).
fn refund_split(charged:u64,budget:u64,seen_rent:u64,sig_fees:u64)->Result<(u64,u64),ProgramError> {
    let back=charged.checked_add(budget).ok_or(OVF)?.checked_sub(seen_rent).ok_or(OVF)?.checked_sub(sig_fees).ok_or(OVF)?;
    Ok((back,seen_rent.checked_add(sig_fees).ok_or(OVF)?))
}
/// Credit `fee` lamports to the float (already checked) and count them in contributions.
fn credit_contribution(float:&AccountView,fee:u64)->ProgramResult {
    float.set_lamports(float.lamports().checked_add(fee).ok_or(OVF)?);
    let mut f=float.try_borrow_mut()?;
    let c=rd_u64(&f,FLOAT_CONTRIB_OFF);
    wr_u64(&mut f,FLOAT_CONTRIB_OFF,c.checked_add(fee).ok_or(OVF)?);
    Ok(())
}
/// V7 7.7: Config's fee-wallet bytes are all zero (no wallet; fees go to the Float). Four word reads.
#[inline(always)]
fn zero32(d:&[u8;32])->bool {
    let w=|i:usize|u64::from_ne_bytes([d[i],d[i+1],d[i+2],d[i+3],d[i+4],d[i+5],d[i+6],d[i+7]]);
    w(0)|w(8)|w(16)|w(24)==0
}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
enum FeeRoute {Float,Wallet}
/// V7 7.7 pure core. `dest`: Config's fee-wallet bytes (zero = none). `passed`: the address of the fee-wallet
/// account the caller passed, if any. With no wallet set none may be passed (the System program's address is zero,
/// so it can never pass as one) and the fee goes to the Float. With one set, the passed account must be exactly it
/// (the address never comes from instruction data) and writable. Nobody stuck (7.8): a wallet that would stay under
/// its rent minimum after the credit (for example an emptied hot key) does not block the payout; that fee goes to the
/// Float, where governance can move it (op 61). `under_rent` is only asked when the wallet is the passed one.
fn fee_route(dest:&[u8;32],passed:Option<(&[u8],bool)>,under_rent:impl FnOnce()->Result<bool,ProgramError>)->Result<FeeRoute,ProgramError> {
    match passed {
        None=>{check(G_FEE_DEST,zero32(dest))?;Ok(FeeRoute::Float)}
        Some((p,writable))=>{
            check(G_FEE_DEST,!zero32(dest) && p==dest.as_slice() && writable)?;
            Ok(if under_rent()? {FeeRoute::Float} else {FeeRoute::Wallet})
        }
    }
}
/// Op 41: the account a fee of `fee` lamports goes to: Some(wallet), or None for the Float (counted in contributions).
fn fee_sink<'a>(cfg:&AccountView,passed:Option<&'a AccountView>,fee:u64)->Result<Option<&'a AccountView>,ProgramError> {
    let c=cfg.try_borrow()?;
    let dest:&[u8;32]=c[FEE_DEST_OFF..FEE_DEST_OFF+32].try_into().unwrap();
    let route=fee_route(dest,passed.map(|w|(w.address().as_ref(),w.is_writable())),|| match passed {
        Some(w) if fee>0=>wallet_cannot_take(w,fee),
        _=>Ok(false),
    })?;
    Ok(if route==FeeRoute::Wallet {passed} else {None})
}
/// Ops 41 and 55: `true` when the wallet cannot take `fee` now, and that fee goes to the Float (counted): it is not a
/// plain System account (r29 L-3: op 66 checked it, but the key holder may since have assigned or closed and
/// re-created it as a program-owned or data-holding account), or it would stay under its rent minimum after the
/// credit. CU: a System wallet holding at least FEE_WALLET_SURE is rent-exempt without the sysvar read.
#[inline(always)]
fn wallet_cannot_take(w:&AccountView,fee:u64)->Result<bool,ProgramError> {
    if unsafe {w.owner()}!=&SYSTEM || w.data_len()!=0 {return Ok(true);}
    let after=w.lamports().checked_add(fee).ok_or(OVF)?;
    if after>=FEE_WALLET_SURE {Ok(false)} else {Ok(after<Rent::get()?.try_minimum_balance(0)?)}
}
/// Op 55's fee sink: the float (checked) while Config has no fee wallet, else exactly that wallet, writable. The
/// Float (checked, writable) is always passed too: like op 41 (reviewer r28 L2), a fee the wallet cannot take without
/// staying under its rent minimum goes to the Float, counted, so an emptied rent wallet never blocks an append.
fn append_fee_sink<'a>(pid:&Address,sink:&'a AccountView,cfg:&AccountView,float:&AccountView)->Result<Option<&'a AccountView>,ProgramError> {
    check_config(pid,cfg,false)?;
    let set={
        let c=cfg.try_borrow()?;
        let dest:&[u8;32]=c[FEE_DEST_OFF..FEE_DEST_OFF+32].try_into().unwrap();
        if zero32(dest) {false} else {check(G_FEE_DEST,sink.address().as_ref()==dest.as_slice() && sink.is_writable())?;true}
    };
    check_float(pid,float,true)?;
    if set {Ok(Some(sink))} else {check_float(pid,sink,true)?;Ok(None)}
}
/// Op 55: credit `fee` to the wallet unless it would stay under rent, else to the Float (counted).
fn credit_append_fee(wallet:Option<&AccountView>,float:&AccountView,fee:u64)->ProgramResult {
    let to=match wallet {Some(w) if !wallet_cannot_take(w,fee)? =>Some(w),_=>None};
    credit_fee(to,float,fee)
}
/// Credit a fee: to the wallet when one is set and can take it, else to the Float (checked) and its contributions.
fn credit_fee(sink:Option<&AccountView>,float:&AccountView,fee:u64)->ProgramResult {
    match sink {
        Some(w)=>{w.set_lamports(w.lamports().checked_add(fee).ok_or(OVF)?);Ok(())}
        None=>credit_contribution(float,fee),
    }
}
fn remember_signer(keys:&mut [[u8;32];16],n:&mut usize,k:&[u8])->Result<(),ProgramError> {
    if k.len()!=32 {return Err(ProgramError::InvalidInstructionData);}
    // F3b: compare the first 8 bytes as one word before the full key (no memcmp call per stored key).
    let head=u64::from_le_bytes([k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7]]);
    for i in 0..*n {
        let s=&keys[i];
        if u64::from_le_bytes([s[0],s[1],s[2],s[3],s[4],s[5],s[6],s[7]])==head && s.as_slice()==k {return Ok(());}
    }
    if *n>=16 {return Err(ProgramError::InvalidInstructionData);}
    keys[*n].copy_from_slice(k);
    *n+=1;
    Ok(())
}
/// Unique signers on this instruction. The instructions sysvar is not an account of op 53 or op 56.
fn signer_units(a:&[AccountView])->Result<u16,ProgramError> {
    let mut keys=[[0u8;32];16];
    let mut n=0usize;
    for acc in a { if acc.is_signer() {remember_signer(&mut keys,&mut n,acc.address().as_ref())?;} }
    Ok(n as u16)
}
/// Unique signers in this transaction, from the instructions sysvar. Compute-budget instructions
/// carry no accounts. A signer who appears in no instruction is not visible here.
fn tx_signer_count(data:&[u8])->Result<u16,ProgramError> {
    if data.len()<2 {return Err(ProgramError::InvalidInstructionData);}
    let num=u16::from_le_bytes([data[0],data[1]]) as usize;
    if 2+num*2+2>data.len() {return Err(ProgramError::InvalidInstructionData);}
    let mut keys=[[0u8;32];16];
    let mut n=0usize;
    for i in 0..num {
        let at=2+i*2;
        let off=u16::from_le_bytes([data[at],data[at+1]]) as usize;
        if off+2>data.len() {return Err(ProgramError::InvalidInstructionData);}
        let nacc=u16::from_le_bytes([data[off],data[off+1]]) as usize;
        for j in 0..nacc {
            let rec=off+2+j*IX_ACCOUNT_LEN;
            if rec+IX_ACCOUNT_LEN>data.len() {return Err(ProgramError::InvalidInstructionData);}
            if data[rec]&1==0 {continue;}
            remember_signer(&mut keys,&mut n,&data[rec+1..rec+33])?;
        }
    }
    Ok(n as u16)
}
/// Add this transaction's signature count once. Op 53 already wrote its own. A later instruction
/// of this program in the same transaction does not add again. A missing instructions account fails.
fn deposit_note(pid:&Address,pending:&AccountView,a:&[AccountView])->Result<u16,ProgramError> {
    let add={
        let sys=ix_sysvar(a)?;
        if below_top() || earlier_program_ix(&sys,pid)?.is_some() {0} else {tx_signer_count(&sys)?}
    };
    let mut d=pending.try_borrow_mut()?;
    let n=rd_u16(&d,PEND_TX).saturating_add(add);
    wr_u16(&mut d,PEND_TX,n);
    Ok(n)
}
fn birth_tx_count(pid:&Address,a:&[AccountView])->Result<u16,ProgramError> {
    // This transaction's signatures, plus one for the stake transaction when it already landed on its own.
    let sys=ix_sysvar(a)?;
    if below_top() {return Ok(0);}
    let birth_sigs=tx_signer_count(&sys)?;
    match earlier_program_ix(&sys,pid)? {
        Some(i) if earlier_is_stake_create(&sys,i)? => Ok(birth_sigs),
        _ => Ok(birth_sigs.saturating_add(1)),
    }
}
fn set_payout_return(txc:u16,k:u64) {
    let mut b=[0u8;10];
    b[0..2].copy_from_slice(&txc.to_le_bytes());
    b[2..10].copy_from_slice(&k.to_le_bytes());
    #[cfg(target_os="solana")]
    unsafe {pinocchio::syscalls::sol_set_return_data(b.as_ptr(),b.len() as u64);}
}
/// Float rent promised at session creation: phase 1 (input at its 12,800-byte maximum, progress, output).
/// Attach (op 39) sweeps them back to the float and releases what is left of the promise (DESIGN 5.0b).
fn rest_of_session_rent(rent:&Rent)->Result<u64,ProgramError> {
    let r0=rent.try_minimum_balance(MAX_INPUT_BYTES)?;
    let r1=rent.try_minimum_balance(SIZES[1])?;
    let r2=rent.try_minimum_balance(SIZES[2])?;
    r0.checked_add(r1).and_then(|x|x.checked_add(r2)).ok_or(ProgramError::ArithmeticOverflow)
}
/// `true` when `lamports` can pay `floor + reserved + need` without spending another session's promise.
fn free_after_reserve(lamports:u64,floor:u64,reserved:u64,need:u64)->bool {lamports.saturating_sub(floor).saturating_sub(reserved)>=need}
/// B-10 pure core: the float counters after admitting a new session, `(reserved, outstanding)`.
/// `short` is fronted now; the promise `rest` stays in the float.
fn admit_t(lamports:u64,floor:u64,reserved:u64,outstanding:u64,short:u64,rest:u64)->Result<(u64,u64),ProgramError> {
    let need=short.checked_add(rest).ok_or(ProgramError::ArithmeticOverflow)?;
    check(G_FLOAT_SHORT,free_after_reserve(lamports,floor,reserved,need))?;
    Ok((reserved.checked_add(rest).ok_or(ProgramError::ArithmeticOverflow)?,outstanding.checked_add(short).ok_or(ProgramError::ArithmeticOverflow)?))
}
/// B-10 pure core: a later float-funded role spends `short` of the session's promise, `(reserved, outstanding, promise)`.
fn draw_t(lamports:u64,floor:u64,reserved:u64,outstanding:u64,promise:u64,short:u64)->Result<(u64,u64,u64),ProgramError> {
    check(G_FLOAT_SHORT,promise>=short)?;
    check(G_FLOAT_SHORT,reserved>=short)?;
    // `reserved` is still sitting in the account. A debit that breaks `lamports >= floor + reserved` is refused.
    check(G_FLOAT_SHORT,lamports>=floor.saturating_add(reserved))?;
    Ok((reserved-short,outstanding.checked_add(short).ok_or(ProgramError::ArithmeticOverflow)?,promise-short))
}
/// B-10 pure core: `reserved` after a session's leftover promise is released.
fn release_t(reserved:u64,promise:u64)->Result<u64,ProgramError> {reserved.checked_sub(promise).ok_or(ProgramError::ArithmeticOverflow)}
/// B-10 pure core: `outstanding` after fronted rent comes back.
fn return_t(outstanding:u64,lamports:u64)->Result<u64,ProgramError> {outstanding.checked_sub(lamports).ok_or(ProgramError::ArithmeticOverflow)}
/// B-10 pure core: what a governance move takes from the float. Kind 62 (wind-down) takes everything above the
/// floor and only with no session open; the contribution move takes the contributions, at most the unreserved spare.
fn gov_float_amount(kind:u8,lamports:u64,floor:u64,reserved:u64,outstanding:u64,contributions:u64)->Result<u64,ProgramError> {
    if kind==62 {
        check(G_SESSIONS_ACTIVE,reserved==0 && outstanding==0)?;
        return lamports.checked_sub(floor).ok_or(ProgramError::ArithmeticOverflow);
    }
    let take=contributions.min(lamports.saturating_sub(floor.saturating_add(reserved)));
    check(G_SESSIONS_ACTIVE,take>0)?;
    Ok(take)
}
/// First session create: promise `rest` stays in the float; `short` is fronted immediately.
fn admit_new_session(float:&AccountView,floor:u64,short:u64,rest:u64)->ProgramResult {
    let lamports=float.lamports();
    let mut f=float.try_borrow_mut()?;
    let (reserved,outstanding)=admit_t(lamports,floor,rd_u64(&f,FLOAT_RESERVED_OFF),rd_u64(&f,FLOAT_OUTSTANDING_OFF),short,rest)?;
    wr_u64(&mut f,FLOAT_RESERVED_OFF,reserved);
    wr_u64(&mut f,FLOAT_OUTSTANDING_OFF,outstanding);
    Ok(())
}
/// A later float-funded role spends `short` out of this session's promise. The session account must be writable.
fn draw_session_reserve(float:&AccountView,session:&AccountView,short:u64)->ProgramResult {
    if short==0 {return Ok(());}
    check(36,session.is_writable() && session.data_len()==SESSION_BYTES)?;
    let mut s=session.try_borrow_mut()?;
    let floor=Rent::get()?.try_minimum_balance(FLOAT_BYTES)?;
    let lamports=float.lamports();
    let mut f=float.try_borrow_mut()?;
    let (reserved,outstanding,promise)=draw_t(lamports,floor,rd_u64(&f,FLOAT_RESERVED_OFF),rd_u64(&f,FLOAT_OUTSTANDING_OFF),rd_u64(&s,META_OFF+151),short)?;
    wr_u64(&mut f,FLOAT_RESERVED_OFF,reserved);
    wr_u64(&mut f,FLOAT_OUTSTANDING_OFF,outstanding);
    wr_u64(&mut s,META_OFF+151,promise);
    Ok(())
}
fn return_outstanding(float:&AccountView,lamports:u64)->ProgramResult {
    if lamports==0 {return Ok(());}
    let mut f=float.try_borrow_mut()?;
    let outstanding=return_t(rd_u64(&f,FLOAT_OUTSTANDING_OFF),lamports)?;
    wr_u64(&mut f,FLOAT_OUTSTANDING_OFF,outstanding);
    Ok(())
}
/// What a sweep subtracts from `outstanding`. The fronted amount, never the live balance: a donated
/// lamport would underflow the counter and stick the session.
fn fronted_return(recorded:u64,_live:u64)->u64 {recorded}
fn recorded_fronted(session:&[u8],role:usize)->u64 {
    if role==STAKE_ROLE || role>4 {return 0;}
    if session.len()>=SESSION_BYTES {return rd_u64(session,FRONTED_OFF+role*8);}
    if role==SESSION_ROLE && session.len()>=PARTIAL_FRONTED+8 {return rd_u64(session,PARTIAL_FRONTED);}
    0
}
fn take_fronted(float:&AccountView,recorded:u64,live:u64)->ProgramResult {
    return_outstanding(float,fronted_return(recorded,live))
}
/// Drop whatever this session still holds in `reserved`. A partial session keeps the promise in bytes [0..8].
fn release_session_promise(float:&AccountView,session:&AccountView)->ProgramResult {
    if session.data_len()<8 {return Ok(());}
    let mut s=session.try_borrow_mut()?;
    let off=if s.len()>=SESSION_BYTES {META_OFF+151} else {0};
    let promise=rd_u64(&s,off);
    if promise==0 {return Ok(());}
    let mut f=float.try_borrow_mut()?;
    let reserved=release_t(rd_u64(&f,FLOAT_RESERVED_OFF),promise)?;
    wr_u64(&mut f,FLOAT_RESERVED_OFF,reserved);
    wr_u64(&mut s,off,0);
    Ok(())
}

/// Op 47: one-time initialization of Config PDA and Float PDA (Rule A: transfer shortfall + Allocate + Assign).
/// Accounts: [payer (signer, writable), config PDA (writable), float PDA (writable), System program, ProgramData (readonly)].
/// The payer must be the upgrade authority recorded in the canonical ProgramData account.
/// Data: 47 || governance_vault (32 B) || float_target (u64 LE) || value_cap (u64 LE).
#[inline(never)]
fn init_config_and_float(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_INIT,data.len()==49 && a.len()==5)?;
    check(G_BAD_INIT,a[0].is_signer() && a[0].is_writable() && a[3].address()==&SYSTEM)?;
    let gov=&data[1..33];
    let float_target=rd_u64(data,33);
    let value_cap=rd_u64(data,41);
    check(G_BAD_INIT,gov.iter().any(|&b|b!=0) && value_cap>0)?;
    require_upgrade_authority(pid,&a[0],&a[4])?;
    let (ckey,cbump)=config_pda(pid);
    let (fkey,fbump)=float_pda(pid);
    check(G_BAD_INIT,a[1].address()==&ckey && a[1].is_writable() && unsafe {a[1].owner()}==&SYSTEM && a[1].data_len()==0)?;
    check(G_BAD_INIT,a[2].address()==&fkey && a[2].is_writable() && unsafe {a[2].owner()}==&SYSTEM && a[2].data_len()==0)?;
    let rent=Rent::get()?;
    let cshort=rent.try_minimum_balance(CONFIG_BYTES)?.saturating_sub(a[1].lamports());
    if cshort>0 {cpi_transfer(&a[0],&a[1],cshort)?;}
    let cb=[cbump];let cseeds=[Seed::from(b"config-r4".as_slice()),Seed::from(cb.as_slice())];
    alloc_and_assign(pid,&a[1],CONFIG_BYTES as u64,&cseeds)?;
    {
        let mut c=a[1].try_borrow_mut()?;
        c[0]=CONFIG_VERSION;
        c[8..40].copy_from_slice(gov);
        wr_u64(&mut c,40,float_target);
        wr_u64(&mut c,48,value_cap);
        // Launch default: T192 without a cache (suite 4, q = 42, full-path queries). Governance can switch via op 52.
        c[72]=SUITE_T192_NC;
        c[73]=QUERIES_T192;
        wr_u16(&mut c,74,0);
        wr_u64(&mut c,CONTRIB_OFF,MIN_PUBLIC_EXIT);
        wr_u16(&mut c,DEADLINE_OFF,DEADLINE_MAX_SLOTS);
    }
    let fshort=rent.try_minimum_balance(FLOAT_BYTES)?.saturating_sub(a[2].lamports());
    if fshort>0 {cpi_transfer(&a[0],&a[2],fshort)?;}
    let fb=[fbump];let fseeds=[Seed::from(b"float-r4".as_slice()),Seed::from(fb.as_slice())];
    alloc_and_assign(pid,&a[2],FLOAT_BYTES as u64,&fseeds)?;
    {
        let mut f=a[2].try_borrow_mut()?;
        f[0]=ACCOUNT_VERSION;
    }
    Ok(())
}

/// Op 48: permissionless top-up of the Float PDA by anyone at any time.
/// Accounts: [payer (signer, writable), float PDA (writable), System program].
/// Data: 48 || amount (u64 LE).
#[inline(never)]
fn top_up_float(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_TOPUP,data.len()==9 && a.len()==3)?;
    check(G_BAD_TOPUP,a[0].is_signer() && a[0].is_writable() && a[2].address()==&SYSTEM)?;
    let amount=rd_u64(data,1);
    check(G_BAD_TOPUP,amount>0)?;
    check_float(pid,&a[1],true)?;
    cpi_transfer(&a[0],&a[1],amount)
}

/// Op 49: update `float_target` (governing vault only).
/// Accounts: [config PDA (writable), governance_vault (signer)].
/// Data: 49 || action (u8) || new_float_target (u64 LE).
/// A higher or equal target applies now. A lower target waits 48 h (action 0 schedules, 1 activates, 2 cancels).
#[inline(never)]
fn set_float_target(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==10 && a.len()==2)?;
    let action=data[1];
    let new_t=rd_u64(data,2);
    check(G_BAD_GOV_DATA,action<=2)?;
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    let cur=rd_u64(&cfg,40);
    if action==0 {
        if new_t>=cur {
            wr_u64(&mut cfg,40,new_t);
            wr_u64(&mut cfg,76,0);
            wr_i64(&mut cfg,84,0);
        } else {
            let now=Clock::get()?.unix_timestamp;
            wr_u64(&mut cfg,76,new_t);wr_i64(&mut cfg,84,now.checked_add(CAP_TIMELOCK_SECS).ok_or(ProgramError::ArithmeticOverflow)?);
        }
    } else if action==1 {
        let pending=rd_u64(&cfg,76);
        let eta=rd_i64(&cfg,84);
        check(G_NO_PENDING_CAP,pending<cur && eta>0 && new_t==pending)?;
        let now=Clock::get()?.unix_timestamp;
        check(G_TIMELOCK_ACTIVE,now>=eta)?;
        wr_u64(&mut cfg,40,pending);
        wr_u64(&mut cfg,76,0);
        wr_i64(&mut cfg,84,0);
    } else {
        wr_u64(&mut cfg,76,0);
        wr_i64(&mut cfg,84,0);
    }
    Ok(())
}

/// Op 50: update `value_cap` in Config PDA (governing vault full human class-0 vote only).
/// Accounts: [config PDA (writable), governance_vault (signer)].
/// Data: 50 || action (u8) || new_cap (u64 LE).
///   action 0 (set/propose): if new_cap <= value_cap, lower immediately and clear pending;
///                           if new_cap > value_cap, schedule with 48 h timelock.
///   action 1 (activate):    activate scheduled raise once Clock::unix_timestamp >= pending_cap_eta
///                           and new_cap == pending_value_cap.
///   action 2 (cancel):      clear any pending raise.
#[inline(never)]
fn update_value_cap(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==10 && a.len()==2)?;
    let action=data[1];
    let new_cap=rd_u64(data,2);
    check(G_BAD_GOV_DATA,action<=2)?;
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    let cur=rd_u64(&cfg,48);
    if action==0 {
        if new_cap<=cur {
            wr_u64(&mut cfg,48,new_cap);
            wr_u64(&mut cfg,56,0);
            wr_i64(&mut cfg,64,0);
        } else {
            let now=Clock::get()?.unix_timestamp;
            let eta=now.checked_add(CAP_TIMELOCK_SECS).ok_or(ProgramError::ArithmeticOverflow)?;
            wr_u64(&mut cfg,56,new_cap);
            wr_i64(&mut cfg,64,eta);
        }
    } else if action==1 {
        let pending=rd_u64(&cfg,56);
        let eta=rd_i64(&cfg,64);
        check(G_NO_PENDING_CAP,pending>cur && eta>0 && new_cap==pending)?;
        let now=Clock::get()?.unix_timestamp;
        check(G_TIMELOCK_ACTIVE,now>=eta)?;
        wr_u64(&mut cfg,48,pending);
        wr_u64(&mut cfg,56,0);
        wr_i64(&mut cfg,64,0);
    } else {
        wr_u64(&mut cfg,56,0);
        wr_i64(&mut cfg,64,0);
    }
    Ok(())
}

/// Op 51 waits out its own 48 h. Scheduling does not move lamports and does not ask the floors;
/// activation does, against the float as it is then. One governance move is pending at a time.
fn withdraw_due(now:i64,eta:i64)->bool {now>=eta}
/// Ops 51, 61, and 62 share config byte 1. A schedule while that byte is set would overwrite it.
fn slot_is_free(kind:u8)->bool {kind==0}
/// Cancel of an empty slot is a no-op. Cancel of another op's move is refused.
fn cancel_matches(pending:u8,op:u8)->bool {pending==0 || pending==op}
/// Op 51: withdraw seeded principal from the Float PDA (governing vault only).
/// Accounts: [config PDA (writable), float PDA (writable), governance_vault (signer), recipient (writable)].
/// Data: 51 || action (0 schedule, 1 activate, 2 cancel) || amount (u64 LE).
#[inline(never)]
fn withdraw_float(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==10 && a.len()==4)?;
    let action=data[1];
    let amount=rd_u64(data,2);
    check(G_BAD_GOV_DATA,action<=2 && a[3].is_writable() && a[3].address()!=a[1].address())?;
    check_config(pid,&a[0],true)?;
    check_float(pid,&a[1],true)?;
    {
        let mut cfg=a[0].try_borrow_mut()?;
        check_governance(&cfg,&a[2])?;
        if action==0 {
            check(G_BAD_GOV_DATA,amount>0)?;
            check(G_NO_PENDING_CAP,slot_is_free(cfg[MOVE_KIND_OFF]))?;
            let now=Clock::get()?.unix_timestamp;
            cfg[MOVE_KIND_OFF]=51;
            cfg[MOVE_DEST_OFF..MOVE_DEST_OFF+32].copy_from_slice(a[3].address().as_ref());
            wr_i64(&mut cfg,MOVE_ETA_OFF,now.checked_add(CAP_TIMELOCK_SECS).ok_or(ProgramError::ArithmeticOverflow)?);
        } else if action==2 {
            check(G_NO_PENDING_CAP,cancel_matches(cfg[MOVE_KIND_OFF],51))?;
            if cfg[MOVE_KIND_OFF]==51 {clear_move(&mut cfg);}
        } else {
            let move_eta=rd_i64(&cfg,MOVE_ETA_OFF);
            let pending={let f=a[1].try_borrow()?;rd_u64(&f,FLOAT_WITHDRAW_OFF)};
            check(G_NO_PENDING_CAP,cfg[MOVE_KIND_OFF]==51 && move_eta>0 && pending==amount && amount>0 && cfg[MOVE_DEST_OFF..MOVE_DEST_OFF+32]==*a[3].address().as_ref())?;
            let now=Clock::get()?.unix_timestamp;
            check(G_TIMELOCK_ACTIVE,withdraw_due(now,move_eta))?;
            let floor=Rent::get()?.try_minimum_balance(FLOAT_BYTES)?;
            let (reserved,contributions)={let d=a[1].try_borrow()?;(rd_u64(&d,FLOAT_RESERVED_OFF),rd_u64(&d,FLOAT_CONTRIB_OFF))};
            let keep_sessions=floor.checked_add(reserved).ok_or(ProgramError::ArithmeticOverflow)?;
            let keep_all=keep_sessions.checked_add(contributions).ok_or(ProgramError::ArithmeticOverflow)?;
            let rem=a[1].lamports().checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
            check(G_FLOAT_WITHDRAW_FLOOR,rem>=keep_sessions)?;
            check(G_CONTRIB_LOCKED,rem>=keep_all)?;
            let to_after=a[3].lamports().checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
            a[1].set_lamports(rem);
            a[3].set_lamports(to_after);
            clear_move(&mut cfg);
        }
    }
    {
        let mut f=a[1].try_borrow_mut()?;
        wr_u64(&mut f,FLOAT_WITHDRAW_OFF,if action==0 {amount} else {0});
    }
    Ok(())
}

/// Op 60: set the per-exit contribution. Accounts and actions match op 50.
/// A lower or equal value applies now. A raise waits 48 h. Zero is allowed. Above the hard max is refused.
#[inline(never)]
fn set_contribution(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==10 && a.len()==2)?;
    let action=data[1];
    let new_c=rd_u64(data,2);
    check(G_BAD_GOV_DATA,action<=2)?;
    check(G_CONTRIB_CAP,new_c<=MAX_CONTRIB_LAMPORTS)?;
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    let cur=rd_u64(&cfg,CONTRIB_OFF);
    if action==0 {
        if new_c<=cur {
            wr_u64(&mut cfg,CONTRIB_OFF,new_c);
            wr_u64(&mut cfg,PENDING_CONTRIB_OFF,0);
            wr_i64(&mut cfg,PENDING_CONTRIB_ETA_OFF,0);
        } else {
            let now=Clock::get()?.unix_timestamp;
            let eta=now.checked_add(CAP_TIMELOCK_SECS).ok_or(ProgramError::ArithmeticOverflow)?;
            wr_u64(&mut cfg,PENDING_CONTRIB_OFF,new_c);
            wr_i64(&mut cfg,PENDING_CONTRIB_ETA_OFF,eta);
        }
    } else if action==1 {
        let pending=rd_u64(&cfg,PENDING_CONTRIB_OFF);
        let eta=rd_i64(&cfg,PENDING_CONTRIB_ETA_OFF);
        check(G_NO_PENDING_CAP,pending>cur && eta>0 && new_c==pending)?;
        let now=Clock::get()?.unix_timestamp;
        check(G_TIMELOCK_ACTIVE,now>=eta)?;
        wr_u64(&mut cfg,CONTRIB_OFF,pending);
        wr_u64(&mut cfg,PENDING_CONTRIB_OFF,0);
        wr_i64(&mut cfg,PENDING_CONTRIB_ETA_OFF,0);
    } else {
        wr_u64(&mut cfg,PENDING_CONTRIB_OFF,0);
        wr_i64(&mut cfg,PENDING_CONTRIB_ETA_OFF,0);
    }
    Ok(())
}

/// Op 63: set the session deadline (slots). Accounts and actions match op 60: [config PDA (writable), governance_vault (signer)].
/// Data: 63 || action (u8) || deadline (u16 LE). Every change waits 48 h, shorter or longer.
#[inline(never)]
fn set_session_deadline(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==4 && a.len()==2)?;
    check(G_BAD_GOV_DATA,data[1]<=2)?;
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    let now=Clock::get()?.unix_timestamp;
    let (cur,pending,eta)=deadline_change(data[1],rd_u16(&cfg,DEADLINE_OFF),rd_u16(&cfg,PENDING_DEADLINE_OFF),rd_i64(&cfg,PENDING_DEADLINE_ETA_OFF),rd_u16(data,2),now)?;
    wr_u16(&mut cfg,DEADLINE_OFF,cur);
    wr_u16(&mut cfg,PENDING_DEADLINE_OFF,pending);
    wr_i64(&mut cfg,PENDING_DEADLINE_ETA_OFF,eta);
    Ok(())
}

/// Ops 57 (pause) and 58 (unpause), signed by the governance vault: write the paused byte, Config [180], and
/// nothing else. Effective at once, no expiry. Accounts: [config PDA (writable), governance_vault (signer)]. Data: the
/// op byte only. No funds move.
#[inline(never)]
fn set_paused(pid:&Address,a:&[AccountView],data:&[u8],on:bool)->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==1 && a.len()==2)?;
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    cfg[PAUSED_OFF]=on as u8;
    Ok(())
}

/// Op 65 (V7 rollover, tree-rollover.md 7.4): open tree active+1 as the standby. Permissionless: the payer signs and
/// pays the rent shortfall (our tools sign with the rent wallet, which receives every fee). Allowed only while the
/// active tree is valid, unsealed, has no standby, and is at least 60% full (`may_open`). The new account must be
/// PDA(active+1), System-owned and empty; it may already hold lamports (never CreateAccount: anyone can pre-fund the
/// address). Writes the header (capacity copied from the active tree), the empty root at ring slot 0, root_count 1,
/// the version byte last; then sets the active tree's standby flag. No fee, nothing paid back.
/// Accounts: [payer (signer, writable), pool, active tree (writable), new tree (writable), System]. Data: 65.
#[inline(never)]
fn open_next_tree(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_OPEN_TREE,data.len()==1 && a.len()==5)?;
    check(2,a[0].is_signer() && a[0].is_writable())?;
    let (pkey,_)=pool_pda(pid);
    check(3,a[1].address()==&pkey && unsafe {a[1].owner()}==pid)?;
    let active={let pd=a[1].try_borrow()?;check(19,pd.len()==POOL_BYTES && pd[0]==ACCOUNT_VERSION)?;rd_u32(&pd,POOL_ACTIVE_OFF)};
    check(G_NOT_ACTIVE_TREE,check_tree(pid,&a[2],true)?==active)?;
    let cap_raw={
        let nt=a[2].try_borrow()?;
        check(G_NOT_ACTIVE_TREE,nt[NT_STATE_OFF]==0)?;
        check(G_OPEN_TREE,may_open(rd_u32(&nt,4),tree_cap(&nt),nt[NT_STANDBY_OFF]))?;
        rd_u32(&nt,NT_CAP_OFF)
    };
    let id=active.checked_add(1).ok_or(OVF)?;
    let k=id.to_le_bytes();
    let (key,bump)=Address::find_program_address(&[b"notetree-r4",&k],pid);
    check(G_BAD_NEW_TREE,a[3].address()==&key && a[3].is_writable() && unsafe {a[3].owner()}==&SYSTEM && a[3].data_len()==0)?;
    check(22,a[4].address()==&SYSTEM)?;
    let short=Rent::get()?.try_minimum_balance(NOTETREE_BYTES)?.saturating_sub(a[3].lamports());
    if short>0 {cpi_transfer(&a[0],&a[3],short)?;}
    let b=[bump];
    let seeds=[Seed::from(b"notetree-r4".as_slice()),Seed::from(k.as_slice()),Seed::from(b.as_slice())];
    alloc_and_assign(pid,&a[3],NOTETREE_BYTES as u64,&seeds)?;
    {
        let mut nt=a[3].try_borrow_mut()?;
        nt[1]=pool_stmt::notetree::TREE_DEPTH as u8;
        wr_u16(&mut nt,2,ROOT_RING_LEN as u16);
        wr_u32(&mut nt,12,1);
        wr_u32(&mut nt,NT_ID_OFF,id);
        nt[NT_BUMP_OFF]=bump;
        wr_u32(&mut nt,NT_CAP_OFF,cap_raw);
        nt[RING_OFF..RING_OFF+36].copy_from_slice(&pool_stmt::notetree::empty_root_bytes());
        nt[0]=ACCOUNT_VERSION;
    }
    a[2].try_borrow_mut()?[NT_STANDBY_OFF]=1;
    Ok(())
}

/// Op 66 (V7 7.7): set Config's fee wallet, signed by the governance vault. Effective at once (fees only; no stored
/// funds move). Zero returns every fee to the Float. Data: 66 || address (32 bytes).
/// Accounts: zero address: [config PDA (writable), governance_vault (signer)]; any other address: the same plus the
/// proposed wallet itself (read-only is enough), which must be that address, System-owned, data-less and on the
/// ed25519 curve, so a key-backed wallet and never a PDA (session, tree k, pending, nullifier...) (reviewer r28 L1).
#[inline(never)]
fn set_fee_destination(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==33)?;
    let dest:&[u8;32]=data[1..33].try_into().unwrap();
    check(G_BAD_GOV_DATA,a.len()==(if zero32(dest) {2} else {3}))?;
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    if a.len()==3 {
        let w=&a[2];
        check(G_FEE_DEST,fee_wallet_ok(dest,w.address().as_ref(),unsafe {w.owner()}==&SYSTEM,w.data_len(),||w.address().is_on_curve()))?;
    }
    cfg[FEE_DEST_OFF..FEE_DEST_OFF+32].copy_from_slice(dest);
    Ok(())
}
/// Op 67 (V7 r4, DESIGN-HANDOVER-SIMPLE.md; owner 12-13: "Handover should be simple ... we could do it one at a time"):
/// hand governance (Config [8..40]) to another vault, by an ordinary proposal of the governance vault. Data:
/// 67 || new vault (32 bytes). Accounts: [config PDA (writable), governance vault (signer), the new vault's config].
/// Refused unless the signer is the governance vault (51); the new vault is not it (52); and the third account is a
/// live layout-5 vault config of the vault program whose vault is exactly the new vault (103: owner, size, type,
/// version, both PDAs re-derived from the stored bumps). So governance can never go to a dead or non-vault address.
/// Then every pending schedule is cleared (cap, float, suite, contribution, deadline, the float move slot, the old offer
/// slot): nothing the old vault set waiting can be activated later. Effective at once; no funds move.
#[inline(never)]
fn hand_over_governance(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==33 && a.len()==3)?;
    let who:&[u8;32]=data[1..33].try_into().unwrap();
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    check(G_BAD_GOV_DATA,who!=&cfg[8..40])?;
    check(G_GOV_DEST,is_vault_config(&a[2],who)?)?;
    cfg[8..40].copy_from_slice(who);
    clear_schedules(&mut cfg);
    Ok(())
}
/// Is `c` a live layout-5 vault config of the vault program whose vault is `vault`? (`vault` is checked as the PDA of
/// `c` with the stored bump; the vault program keeps [64..96] equal to that PDA.)
fn is_vault_config(c:&AccountView,vault:&[u8;32])->Result<bool,ProgramError> {
    if unsafe {c.owner()}!=&VAULT_PROGRAM {
        return Ok(false);
    }
    let d=c.try_borrow()?;
    if !(d.len()==VAULT_CONFIG5_SPACE && d[0]==1 && d[1]==5) {
        return Ok(false);
    }
    // The vault's reserved-zero rule (v6 src/v5.rs check_config5): C_OPEN_NONCE [16..24], C_RESERVED5 [1044..1048],
    // C_TAIL [4736..5120]. A config the vault program itself would refuse is not a live vault.
    if !(d[16..24].iter().chain(&d[1044..1048]).chain(&d[4736..VAULT_CONFIG5_SPACE]).all(|b|*b==0)) {
        return Ok(false);
    }
    let cfg_ok=Address::create_program_address(&[&d[32..64],&[d[2]]],&VAULT_PROGRAM).is_ok_and(|x|c.address()==&x);
    Ok(cfg_ok && Address::create_program_address(&[c.address().as_ref(),b"vault",&[d[3]]],&VAULT_PROGRAM).is_ok_and(|x|x.as_ref()==vault))
}
/// Op 67: every pending value and its ETA, the float move slot and the old offer slot, to zero. Live values (the
/// cap, float target, suite, contribution, deadline, pause, fee wallet) stay.
fn clear_schedules(cfg:&mut [u8]) {
    cfg[56..72].fill(0); // pending_value_cap, pending_cap_eta
    cfg[76..104].fill(0); // pending float target and eta; pending suite, queries, cache slots and eta
    cfg[PENDING_CONTRIB_OFF..PENDING_CONTRIB_ETA_OFF+8].fill(0);
    clear_move(cfg); // a scheduled op 51 / 61 / 62 (the Float's op 51 amount is rewritten by the next schedule)
    cfg[PENDING_DEADLINE_OFF..PENDING_DEADLINE_ETA_OFF+8].fill(0);
    cfg[PENDING_GOV_OFF..PENDING_GOV_OFF+32].fill(0);
}
/// Op 66 wallet policy, pure: the passed account is the proposed address, System-owned, data-less, on the curve.
/// The curve check runs last (one syscall). It replaces the r27 refusal list (program id, pool, Config, Float, tree 0,
/// instructions sysvar), all of which it refuses: PDAs are off the curve, the program and sysvar are not System-owned.
fn fee_wallet_ok(dest:&[u8;32],addr:&[u8],system_owned:bool,data_len:usize,on_curve:impl FnOnce()->bool)->bool {
    addr==dest.as_slice() && system_owned && data_len==0 && on_curve()
}

fn clear_move(cfg:&mut [u8]) {
    cfg[MOVE_KIND_OFF]=0;
    cfg[MOVE_DEST_OFF..MOVE_DEST_OFF+32].fill(0);
    wr_i64(cfg,MOVE_ETA_OFF,0);
}

/// Op 61: withdraw contributed lamports, and op 62: migrate spare lamports.
/// Both are governance-only and wait 48 h. Neither may spend a session's reserved promise.
/// Op 62 also waits until no session is still open (`reserved` and `outstanding` are both zero).
/// It sends the float balance above rent, and any pool lamports above rent plus tracked deposits.
/// Accounts: [config PDA (writable), float PDA (writable), governance (signer), dest (writable)].
/// Op 62 adds the pool PDA (writable). A four-account op 62 is rejected.
/// Data: op || action (0 schedule, 1 activate, 2 cancel).
#[inline(never)]
fn move_float(pid:&Address,a:&[AccountView],data:&[u8],kind:u8)->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==2 && a.len()==(if kind==62 {5} else {4}) && (kind==61 || kind==62))?;
    let action=data[1];
    check(G_BAD_GOV_DATA,action<=2 && a[3].is_writable() && a[3].address()!=a[1].address())?;
    check_config(pid,&a[0],true)?;
    check_float(pid,&a[1],true)?;
    if kind==62 {
        let (pkey,_)=pool_pda(pid);
        check(G_BAD_GOV_DATA,a[4].is_writable() && a[4].address()==&pkey && a[3].address()!=a[4].address() && unsafe {a[4].owner()}==pid)?;
        let pd=a[4].try_borrow()?;
        check(19,pd.len()==POOL_BYTES && pd[0]==ACCOUNT_VERSION)?;
    }
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[2])?;
    if action==0 {
        check(G_NO_PENDING_CAP,slot_is_free(cfg[MOVE_KIND_OFF]))?;
        let now=Clock::get()?.unix_timestamp;
        cfg[MOVE_KIND_OFF]=kind;
        cfg[MOVE_DEST_OFF..MOVE_DEST_OFF+32].copy_from_slice(a[3].address().as_ref());
        wr_i64(&mut cfg,MOVE_ETA_OFF,now.checked_add(CAP_TIMELOCK_SECS).ok_or(ProgramError::ArithmeticOverflow)?);
        return Ok(());
    }
    if action==2 {
        check(G_NO_PENDING_CAP,cancel_matches(cfg[MOVE_KIND_OFF],kind))?;
        if cfg[MOVE_KIND_OFF]==kind {clear_move(&mut cfg);}
        return Ok(());
    }
    let move_eta=rd_i64(&cfg,MOVE_ETA_OFF);
    check(G_NO_PENDING_CAP,cfg[MOVE_KIND_OFF]==kind && move_eta>0 && cfg[MOVE_DEST_OFF..MOVE_DEST_OFF+32]==*a[3].address().as_ref())?;
    let now=Clock::get()?.unix_timestamp;
    check(G_TIMELOCK_ACTIVE,now>=move_eta)?;
    let floor=Rent::get()?.try_minimum_balance(FLOAT_BYTES)?;
    let (reserved,outstanding,contributions)={
        let d=a[1].try_borrow()?;
        (rd_u64(&d,FLOAT_RESERVED_OFF),rd_u64(&d,FLOAT_OUTSTANDING_OFF),rd_u64(&d,FLOAT_CONTRIB_OFF))
    };
    let amount=gov_float_amount(kind,a[1].lamports(),floor,reserved,outstanding,contributions)?;
    let pool_extra=if kind==62 {
        let rent=Rent::get()?.try_minimum_balance(POOL_BYTES)?;
        let tracked={let p=a[4].try_borrow()?;rd_u64(&p,POOL_TRACKED_OFF)};
        pool_surplus(a[4].lamports(),rent,tracked)
    } else {0};
    check(G_BAD_GOV_DATA,amount>0 || pool_extra>0)?;
    let mut dest_lamports=a[3].lamports();
    if amount>0 {
        dest_lamports=dest_lamports.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
        a[1].set_lamports(a[1].lamports()-amount);
    }
    if pool_extra>0 {
        dest_lamports=dest_lamports.checked_add(pool_extra).ok_or(ProgramError::ArithmeticOverflow)?;
        a[4].set_lamports(a[4].lamports()-pool_extra);
    }
    a[3].set_lamports(dest_lamports);
    {
        let mut f=a[1].try_borrow_mut()?;
        if kind==62 {
            wr_u64(&mut f,FLOAT_CONTRIB_OFF,0);
        } else {
            let left=rd_u64(&f,FLOAT_CONTRIB_OFF);
            wr_u64(&mut f,FLOAT_CONTRIB_OFF,left.checked_sub(amount).ok_or(ProgramError::ArithmeticOverflow)?);
        }
    }
    clear_move(&mut cfg);
    Ok(())
}

/// Op 52: switch security suite (governing vault only).
/// Accounts: [config PDA (writable), governance_vault (signer)].
/// Data: 52 || action (u8) || suite_id (u8) || min_queries (u8) || cache_slots (u16 LE).
/// More queries apply now. Fewer queries wait 48 h (action 0 schedules, 1 activates, 2 cancels).
#[inline(never)]
fn set_security_suite(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_GOV_DATA,data.len()==6 && a.len()==2)?;
    let action=data[1];
    let suite_id=data[2];let min_queries=data[3];let cache_slots=rd_u16(data,4);
    check(G_BAD_GOV_DATA,action<=2)?;
    if action!=2 {check(G_BAD_SUITE,valid_suite(suite_id,min_queries,cache_slots))?;}
    check_config(pid,&a[0],true)?;
    let mut cfg=a[0].try_borrow_mut()?;
    check_governance(&cfg,&a[1])?;
    if action==0 {
        if min_queries>=cfg[73] {
            cfg[72]=suite_id;cfg[73]=min_queries;wr_u16(&mut cfg,74,cache_slots);
            cfg[92]=0;cfg[93]=0;wr_u16(&mut cfg,94,0);wr_i64(&mut cfg,96,0);
        } else {
            let now=Clock::get()?.unix_timestamp;
            cfg[92]=suite_id;cfg[93]=min_queries;wr_u16(&mut cfg,94,cache_slots);wr_i64(&mut cfg,96,now.checked_add(CAP_TIMELOCK_SECS).ok_or(ProgramError::ArithmeticOverflow)?);
        }
    } else if action==1 {
        let eta=rd_i64(&cfg,96);
        check(G_NO_PENDING_CAP,cfg[92]==suite_id && cfg[93]==min_queries && rd_u16(&cfg,94)==cache_slots && cfg[93]<cfg[73] && eta>0)?;
        let now=Clock::get()?.unix_timestamp;
        check(G_TIMELOCK_ACTIVE,now>=eta)?;
        cfg[72]=suite_id;cfg[73]=min_queries;wr_u16(&mut cfg,74,cache_slots);
        cfg[92]=0;cfg[93]=0;wr_u16(&mut cfg,94,0);wr_i64(&mut cfg,96,0);
    } else {
        cfg[92]=0;cfg[93]=0;wr_u16(&mut cfg,94,0);wr_i64(&mut cfg,96,0);
    }
    Ok(())
}

/// Op 54: one-time Rule A initialization of Pool PDA (104 B) and NoteTree PDA (10,240 B).
/// Accounts: [payer (signer, writable), pool PDA (writable), notetree PDA (writable), System program, ProgramData (readonly)].
/// The payer must be the upgrade authority recorded in the canonical ProgramData account.
/// Data: 54 || max_pub_amount (u64 LE).
#[inline(never)]
fn init_pool_and_tree(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_INIT,data.len()==9 && a.len()==5)?;
    check(G_BAD_INIT,a[0].is_signer() && a[0].is_writable() && a[3].address()==&SYSTEM)?;
    let max_pub=rd_u64(data,1);
    check(G_BAD_INIT,max_pub>0)?;
    require_upgrade_authority(pid,&a[0],&a[4])?;
    let (pkey,pbump)=pool_pda(pid);
    let (tkey,tbump)=notetree_pda(pid);
    check(G_BAD_INIT,a[1].address()==&pkey && a[1].is_writable() && unsafe {a[1].owner()}==&SYSTEM && a[1].data_len()==0)?;
    check(G_BAD_INIT,a[2].address()==&tkey && a[2].is_writable() && unsafe {a[2].owner()}==&SYSTEM && a[2].data_len()==0)?;
    let rent=Rent::get()?;
    let pshort=rent.try_minimum_balance(POOL_BYTES)?.saturating_sub(a[1].lamports());
    if pshort>0 {cpi_transfer(&a[0],&a[1],pshort)?;}
    let pb=[pbump];let pseeds=[Seed::from(b"pool-r4".as_slice()),Seed::from(pb.as_slice())];
    alloc_and_assign(pid,&a[1],POOL_BYTES as u64,&pseeds)?;
    let tshort=rent.try_minimum_balance(NOTETREE_BYTES)?.saturating_sub(a[2].lamports());
    if tshort>0 {cpi_transfer(&a[0],&a[2],tshort)?;}
    let tb=[tbump];let tseeds=[Seed::from(b"notetree-r4".as_slice()),Seed::from(tb.as_slice())];
    alloc_and_assign(pid,&a[2],NOTETREE_BYTES as u64,&tseeds)?;
    let empty_root=pool_stmt::notetree::empty_root_bytes();
    {
        let mut p=a[1].try_borrow_mut()?;
        p[0]=ACCOUNT_VERSION;
        p[4..40].copy_from_slice(&empty_root);
        wr_u64(&mut p,40,max_pub);
        wr_u64(&mut p,POOL_TRACKED_OFF,0);
    }
    {
        let mut nt=a[2].try_borrow_mut()?;
        nt[0]=ACCOUNT_VERSION;
        nt[1]=pool_stmt::notetree::TREE_DEPTH as u8;
        wr_u16(&mut nt,2,ROOT_RING_LEN as u16);
        wr_u32(&mut nt,4,0); // next_index = 0
        wr_u32(&mut nt,8,0); // ring_head = 0
        wr_u32(&mut nt,12,1); // root_count = 1 (EMPTY_ROOT at slot 0)
        wr_u32(&mut nt,NT_PENDING_OFF,0);
        nt[RING_OFF..RING_OFF+36].copy_from_slice(&empty_root);
        #[cfg(feature="rehearsal")]
        wr_u32(&mut nt,NT_CAP_OFF,REHEARSAL_CAP);
    }
    Ok(())
}

/// Op 53: take SOL and record the leaf this program computed. Does not append.
/// The append (op 55) is a separate instruction so the Poseidon commitment and the
/// depth-20 frontier update never share one 1.4M CU budget.
/// Accounts: [depositor (signer, writable), pool, notetree, config (readonly), System, pending PDA, seen PDA].
/// An eighth account, a different signer, means that signer pays the pending and seen rent.
/// The depositor then escrows the contribution plus the reimbursement ceiling on the pending account.
/// Data: 53 || amount (u64 LE) || pre (36 B) || claimed commitment (36 B).
/// The same depositor may retry. A different depositor with the same leaf is rejected. The seen
/// marker stays after append, so a retry cannot pay a second time.
#[inline(never)]
fn deposit(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_DEPOSIT,data.len()==81 && (a.len()==7 || a.len()==8))?;
    let relayed=a.len()==8;
    check(G_BAD_DEPOSIT,a[0].is_signer() && a[0].is_writable() && a[4].address()==&SYSTEM)?;
    if relayed {check(G_BAD_DEPOSIT,a[7].is_signer() && a[7].is_writable() && a[7].address()!=a[0].address())?;}
    let amount=rd_u64(data,1);
    let pre:[u8;36]=data[9..45].try_into().unwrap();
    let claimed:[u8;36]=data[45..81].try_into().unwrap();
    check(G_BAD_DEPOSIT,amount>0 && pool_stmt::notetree::decode_digest(&pre).is_some())?;
    let leaf=pool_stmt::notetree::commit_note_bytes(&pre,amount).ok_or(ProgramError::Custom(100+G_BAD_DEPOSIT))?;
    check(G_DEPOSIT_BIND,claimed==leaf)?;
    let (pkey,_)=pool_pda(pid);
    check(3,a[1].address()==&pkey && unsafe {a[1].owner()}==pid && a[1].is_writable())?;
    let already_in_pool={
        let pd=a[1].try_borrow()?;
        check(19,pd.len()==POOL_BYTES && pd[0]==ACCOUNT_VERSION)?;
        pd[48..84]==leaf
    };
    check_notetree(pid,&a[2],true)?;
    check_config(pid,&a[3],false)?;
    let (pend,bump)=pending_pda(pid,&leaf);
    check(G_BAD_DEPOSIT,a[5].address()==&pend && a[5].is_writable())?;
    if unsafe {a[5].owner()}==pid {
        let d=a[5].try_borrow()?;
        check(G_BAD_DEPOSIT,d.len()==PENDING_BYTES && d[0]==ACCOUNT_VERSION)?;
        check(G_DEPOSIT_BIND,d[9..45]==leaf)?;
        check(G_BAD_DEPOSIT,rd_u64(&d,1)==amount && d[45..77]==*a[0].address().as_ref())?;
        return Ok(());
    }
    check(G_BAD_DEPOSIT,unsafe {a[5].owner()}==&SYSTEM && a[5].data_len()==0)?;
    let (seen,sbump)=seen_pda(pid,&leaf);
    check(G_BAD_DEPOSIT,a[6].address()==&seen && a[6].is_writable())?;
    if unsafe {a[6].owner()}==pid {
        let d=a[6].try_borrow()?;
        check(G_BAD_DEPOSIT,d.len()==SEEN_BYTES && d[0]==ACCOUNT_VERSION)?;
        check(G_BAD_DEPOSIT,d[1..33]==*a[0].address().as_ref())?;
        return Ok(());
    }
    check(G_BAD_DEPOSIT,unsafe {a[6].owner()}==&SYSTEM && a[6].data_len()==0)?;
    let mut recorded=[0u8;32];
    recorded.copy_from_slice(a[0].address().as_ref());
    if already_in_pool {
        create_seen(pid,&a[0],&recorded,&a[6],&leaf,sbump)?;
        return Ok(());
    }
    // V7 B2: the pause closes this door, where new value enters (next to the value cap). The idempotent retries
    // above admit nothing and stay open.
    check_entry_open(&a[3])?;
    check_value_cap(&a[1],&a[3],amount)?;
    check(G_MIN_DEPOSIT,amount>=MIN_DEPOSIT_LAMPORTS)?;
    let rent=Rent::get()?;
    // P3a: both modes snapshot the fee here and escrow it on the pending account (deposit-self-fee).
    let charged={let cfg=a[3].try_borrow()?;rd_u64(&cfg,CONTRIB_OFF)};
    let k_ceiling=if relayed {
        let seen_rent=rent.try_minimum_balance(SEEN_BYTES)?;
        rent_plus_sigs(seen_rent,MAX_DEPOSIT_TX)?
    } else {0};
    cpi_transfer(&a[0],&a[1],amount)?;
    credit_tracked(&a[1],amount)?;
    let funder=if relayed {&a[7]} else {&a[0]};
    let short=rent.try_minimum_balance(PENDING_BYTES)?.saturating_sub(a[5].lamports());
    if short>0 {cpi_transfer(funder,&a[5],short)?;}
    let b=[bump];
    let seeds=[Seed::from(b"pend-r4".as_slice()),Seed::from(&leaf[..32]),Seed::from(&leaf[32..36]),Seed::from(b.as_slice())];
    alloc_and_assign(pid,&a[5],PENDING_BYTES as u64,&seeds)?;
    // P4 PG-1 (reviewer F1): below top level the signer flags are CPI privileges (caller-signed PDAs among them), not
    // paid transaction signatures: a CPI relayed birth stores 0.
    let birth_sigs=if relayed && !below_top() {signer_units(a)?} else {0};
    {
        let mut d=a[5].try_borrow_mut()?;
        d[0]=ACCOUNT_VERSION;
        wr_u64(&mut d,1,amount);
        d[9..45].copy_from_slice(&leaf);
        d[45..77].copy_from_slice(&recorded);
        if relayed {
            d[PEND_FLAG]=PEND_FLAG_RELAYED;
            d[PEND_RELAYER..PEND_RELAYER+32].copy_from_slice(a[7].address().as_ref());
            wr_u16(&mut d,PEND_TX,birth_sigs);
            wr_u64(&mut d,PEND_BUDGET,k_ceiling);
        }
        wr_u64(&mut d,PEND_CHARGED,charged);
    }
    let escrow=charged.checked_add(k_ceiling).ok_or(ProgramError::ArithmeticOverflow)?;
    if escrow>0 {cpi_transfer(&a[0],&a[5],escrow)?;}
    {
        let mut nt=a[2].try_borrow_mut()?;
        let n=rd_u32(&nt,NT_PENDING_OFF).checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?;
        wr_u32(&mut nt,NT_PENDING_OFF,n);
    }
    create_seen(pid,funder,&recorded,&a[6],&leaf,sbump)?;
    Ok(())
}

/// Op 55: append the leaf stored in the pending PDA, then return that PDA's rent to whoever paid it.
/// Anyone may crank it. The leaf comes from the program-owned account, never from this instruction.
/// Self-paid accounts (V7 7.7, r28 L2): [pending, pool, notetree, depositor, fee sink, config, float]. The escrowed fee
/// goes to the fee sink and the pending rent back to the depositor. The fee sink is the float while Config has no fee
/// wallet (the float is then passed twice), else exactly Config's fee wallet; a fee that would leave that wallet under
/// its rent minimum goes to the float instead (counted). The six-account (r27) and older cranks are refused.
/// Relayed accounts: [pending, pool, notetree, depositor, relayer, fee sink, config, float, instructions sysvar]. The
/// note then pays the relayer's cost and the snapshotted contribution. A seven-account crank of a relayed pending is
/// refused.
/// V7 rollover: `notetree` is always tree 0 (it holds the pool-wide pending counter). While Pool.active is not 0 the
/// active tree follows as one more trailing account and the leaf goes there; while it is 0, no trailing tree.
#[inline(never)]
fn append_pending(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    let self_paid=a.len()==7 || a.len()==8;
    let trailing_tree=a.len()==8 || a.len()==10;
    check(G_BAD_DEPOSIT,data.len()==1 && (7..=10).contains(&a.len()))?;
    check(G_BAD_DEPOSIT,a[0].is_writable() && a[1].is_writable() && a[2].is_writable() && a[3].is_writable())?;
    let (leaf,payer_bytes,relayed,relayer_bytes,charged,budget)={
        check(G_BAD_DEPOSIT,unsafe {a[0].owner()}==pid && a[0].data_len()==PENDING_BYTES)?;
        let d=a[0].try_borrow()?;
        check(G_BAD_DEPOSIT,d[0]==ACCOUNT_VERSION)?;
        let mut leaf=[0u8;36];
        leaf.copy_from_slice(&d[9..45]);
        let mut payer=[0u8;32];
        payer.copy_from_slice(&d[45..77]);
        let mut relayer=[0u8;32];
        relayer.copy_from_slice(&d[PEND_RELAYER..PEND_RELAYER+32]);
        (leaf,payer,d[PEND_FLAG]==PEND_FLAG_RELAYED,relayer,rd_u64(&d,PEND_CHARGED),rd_u64(&d,PEND_BUDGET))
    };
    let (expect,_)=pending_pda(pid,&leaf);
    check(G_BAD_DEPOSIT,a[0].address()==&expect && a[3].address().as_ref()==payer_bytes)?;
    let (pkey,_)=pool_pda(pid);
    check(3,a[1].address()==&pkey && unsafe {a[1].owner()}==pid)?;
    let active={let pd=a[1].try_borrow()?;check(19,pd.len()==POOL_BYTES && pd[0]==ACCOUNT_VERSION)?;rd_u32(&pd,POOL_ACTIVE_OFF)};
    check_notetree(pid,&a[2],true)?;
    {
        let nt=a[2].try_borrow()?;
        check(G_BAD_DEPOSIT,rd_u32(&nt,NT_PENDING_OFF)>0)?;
    }
    check(G_NOT_ACTIVE_TREE,trailing_tree==(active!=0))?;
    let target=if active==0 {&a[2]} else {
        let t=&a[a.len()-1];
        check(G_NOT_ACTIVE_TREE,check_tree(pid,t,true)?==active)?;
        t
    };
    // V7 7.7: the fee sink is a[4] (self-paid) or a[5] (relayed), with Config and then the Float right after it.
    let si=if self_paid {4} else {5};
    let fee_wallet=append_fee_sink(pid,&a[si],&a[si+1],&a[si+2])?;
    let txc=if self_paid {
        check(G_DEPOSIT_RELAY,!relayed)?;
        0
    } else {
        check(G_BAD_DEPOSIT,relayed && a[4].is_writable() && a[4].address().as_ref()==relayer_bytes && a[4].address()!=a[3].address())?;
        let units=deposit_note(pid,&a[0],a)?;
        check(G_DEPOSIT_SIGS,units<=MAX_DEPOSIT_TX)?;
        units
    };
    {
        let mut nt=target.try_borrow_mut()?;
        let mut pd=a[1].try_borrow_mut()?;
        notetree_append(&mut nt,&mut pd,&leaf)?;
    }
    {
        let mut nt=a[2].try_borrow_mut()?;
        let n=rd_u32(&nt,NT_PENDING_OFF);
        wr_u32(&mut nt,NT_PENDING_OFF,n-1);
    }
    if self_paid {
        if charged>0 {
            let pend=a[0].lamports().checked_sub(charged).ok_or(ProgramError::InsufficientFunds)?;
            a[0].set_lamports(pend);
            credit_append_fee(fee_wallet,&a[6],charged)?;
        }
        return sweep(pid,&a[0],&a[3]);
    }
    let seen_rent=Rent::get()?.try_minimum_balance(SEEN_BYTES)?;
    let (k,deposit_fee,refund)=append_split(budget,charged,deposit_k(seen_rent,txc)?)?;
    let mut pend=a[0].lamports().checked_sub(k).ok_or(ProgramError::InsufficientFunds)?;
    pend=pend.checked_sub(deposit_fee).ok_or(ProgramError::InsufficientFunds)?;
    pend=pend.checked_sub(refund).ok_or(ProgramError::InsufficientFunds)?;
    a[0].set_lamports(pend);
    a[4].set_lamports(a[4].lamports().checked_add(k).ok_or(ProgramError::ArithmeticOverflow)?);
    if refund>0 {a[3].set_lamports(a[3].lamports().checked_add(refund).ok_or(ProgramError::ArithmeticOverflow)?);}
    if deposit_fee>0 {credit_append_fee(fee_wallet,&a[7],deposit_fee)?;}
    sweep(pid,&a[0],&a[4])
}

/// Op 56: return a pending deposit that cannot be appended right now.
/// V7 rollover (reviewer HIGH-4): allowed only while the active tree is at its last slot and the next tree does not
/// exist (`refund_open`), the one state where op 55 fails. The stored depositor must sign. The seen marker stays.
/// While Pool.active is not 0, the active tree (read-only) follows as one more trailing account.
/// Self-paid accounts: [pending, pool, notetree, depositor (signer)].
/// A relayed refund adds the relayer. The relayer gets the pending rent, the seen rent, and the
/// signature fees already counted. When the relayer signs this transaction, its signatures are
/// counted too: that signer can be the fee payer. The contribution is not taken. A four-account
/// refund of a relayed pending is refused.
#[inline(never)]
fn refund_pending(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_BAD_DEPOSIT,data.len()==1 && (4..=6).contains(&a.len()))?;
    check(G_BAD_DEPOSIT,a[0].is_writable() && a[1].is_writable() && a[2].is_writable() && a[3].is_writable() && a[3].is_signer())?;
    let (leaf,amount,stored_payer,relayed,relayer_bytes,charged,budget,stored_tx)={
        check(G_BAD_DEPOSIT,unsafe {a[0].owner()}==pid && a[0].data_len()==PENDING_BYTES)?;
        let d=a[0].try_borrow()?;
        check(G_BAD_DEPOSIT,d[0]==ACCOUNT_VERSION)?;
        let mut leaf=[0u8;36];
        leaf.copy_from_slice(&d[9..45]);
        let amount=rd_u64(&d,1);
        let mut stored_payer=[0u8;32];
        stored_payer.copy_from_slice(&d[45..77]);
        let mut relayer=[0u8;32];
        relayer.copy_from_slice(&d[PEND_RELAYER..PEND_RELAYER+32]);
        (leaf,amount,stored_payer,d[PEND_FLAG]==PEND_FLAG_RELAYED,relayer,rd_u64(&d,PEND_CHARGED),rd_u64(&d,PEND_BUDGET),rd_u16(&d,PEND_TX))
    };
    let (pend_key,_)=pending_pda(pid,&leaf);
    check(G_BAD_DEPOSIT,a[0].address()==&pend_key && a[3].is_signer() && a[3].address().as_ref()==stored_payer)?;
    let (pkey,_)=pool_pda(pid);
    check(3,a[1].address()==&pkey && unsafe {a[1].owner()}==pid)?;
    let active={let pd=a[1].try_borrow()?;check(19,pd.len()==POOL_BYTES && pd[0]==ACCOUNT_VERSION)?;rd_u32(&pd,POOL_ACTIVE_OFF)};
    check_notetree(pid,&a[2],true)?;
    let base=a.len()-(active!=0) as usize;
    check(G_BAD_DEPOSIT,base==4 || base==5)?;
    {
        let t=if active==0 {&a[2]} else {
            let t=&a[a.len()-1];
            check(G_NOT_ACTIVE_TREE,check_tree(pid,t,false)?==active)?;
            t
        };
        let nt=t.try_borrow()?;
        check(G_REFUND_OPEN,refund_open(rd_u32(&nt,4),tree_cap(&nt),nt[NT_STANDBY_OFF]))?;
    }
    let pool_min=Rent::get()?.try_minimum_balance(POOL_BYTES)?;
    let pool_after=a[1].lamports().checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
    if pool_after<pool_min {return Err(ProgramError::InsufficientFunds);}
    let payer_after=a[3].lamports().checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
    a[1].set_lamports(pool_after);
    a[3].set_lamports(payer_after);
    debit_tracked(&a[1],amount)?;
    {
        let mut nt=a[2].try_borrow_mut()?;
        let n=rd_u32(&nt,NT_PENDING_OFF);
        check(G_BAD_DEPOSIT,n>0)?;
        wr_u32(&mut nt,NT_PENDING_OFF,n.saturating_sub(1));
    }
    if base==4 {
        check(G_DEPOSIT_RELAY,!relayed)?;
        return sweep(pid,&a[0],&a[3]);
    }
    check(G_BAD_DEPOSIT,relayed && a[4].is_writable() && a[4].address().as_ref()==relayer_bytes && a[4].address()!=a[3].address())?;
    // P4 PG-1 (reviewer F1): a CPI refund adds no signatures (the stored count only).
    let units=if a[4].is_signer() && !below_top() {stored_tx.saturating_add(signer_units(a)?)} else {stored_tx};
    let sig_fees=deposit_k(0,units)?;
    let seen_rent=Rent::get()?.try_minimum_balance(SEEN_BYTES)?;
    let (back,to_relayer)=refund_split(charged,budget,seen_rent,sig_fees)?;
    let pend=a[0].lamports().checked_sub(back).ok_or(ProgramError::InsufficientFunds)?.checked_sub(to_relayer).ok_or(ProgramError::InsufficientFunds)?;
    a[0].set_lamports(pend);
    if back>0 {a[3].set_lamports(a[3].lamports().checked_add(back).ok_or(ProgramError::ArithmeticOverflow)?);}
    a[4].set_lamports(a[4].lamports().checked_add(to_relayer).ok_or(ProgramError::ArithmeticOverflow)?);
    sweep(pid,&a[0],&a[4])
}

/// Op 43. Accounts: float PDA, payer (signer), target PDA, System program, prerequisite PDA, config PDA.
/// The session role also passes the pool PDA, the notetree PDA and the declared nullifier PDA, all read-only.
/// Data: 43 || input SHA256 || role u8 || input length u16 LE (role 0 only).
/// Session data is 145 bytes: that prefix, the proof's 36-byte root, then sign || recipient || amount || nfhash.
/// Birth reads the nullifier PDA once: a status-2 tombstone there makes the session late (G14, G17). Grows ignore it.
/// Order: query (stake) -> session -> others. The stake and the session birth belong in one transaction:
/// a root outside the ring fails the birth, and the stake creation rolls back with it.
/// Repeating op 43 grows the account by up to 10,240 B. The first session instruction checks the ring and
/// stores the root at bytes [8..44] (flag at byte 44). Later grows must repeat that same root and do not
/// consult the ring again, so appends during proving cannot move the pin. At full size the stored root is
/// copied into the meta. A resend at full size is accepted unchanged and does not move the pin.
#[inline(never)]
fn create(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(26,data.len()>=36)?;
    let digest=&data[1..33];let role=data[33] as usize;
    // Role 4 (cache) is retired with the cached suites (P1a, `dead-role-4`).
    check(27,role<6 && role!=4)?;
    let declared=if role==SESSION_ROLE {
        check(26,data.len()==SESSION_IX_BYTES && account_len(a,9))?;
        let mut root=[0u8;36];
        root.copy_from_slice(&data[36..72]);
        let sign=data[72];
        let mut recip=[0u8;32];
        recip.copy_from_slice(&data[73..105]);
        let amount=rd_u64(data,105);
        let mut nf=[0u8;32];
        nf.copy_from_slice(&data[113..145]);
        Some((root,sign,recip,amount,nf))
    } else {
        check(26,data.len()==36 && account_len(a,6))?;
        None
    };
    let req_sz=u16::from_le_bytes([data[34],data[35]]) as usize;
    check(28,role!=0 || (req_sz>0 && req_sz<=MAX_INPUT_BYTES))?;
    check(2,a[1].is_signer() && a[1].is_writable())?;
    check_float(pid,&a[0],true)?;
    check(22,a[3].address()==&SYSTEM)?;
    check_config(pid,&a[5],false)?;
    let (suite_id,min_queries,cfg_slots)={
        let cfg=a[5].try_borrow()?;
        let s=(cfg[72],cfg[73],rd_u16(&cfg,74));
        check(G_BAD_SUITE,valid_suite(s.0,s.1,s.2))?;
        s
    };
    let (key,bump)=Address::find_program_address(&[b"r4",a[1].address().as_ref(),digest,ROLES[role]],pid);
    check(29,a[2].address()==&key && a[2].is_writable())?;
    let pre=match role {STAKE_ROLE=>STAKE_ROLE,SESSION_ROLE=>STAKE_ROLE,_=>SESSION_ROLE};
    check(36,a[4].address()==&pda(pid,a[1].address(),digest,ROLES[pre]))?;
    if role!=STAKE_ROLE {check(36,unsafe {a[4].owner()}==pid && a[4].data_len()==SIZES[pre])?;}
    // Roles 0, 1 and 2 spend this session's promise, so the session account has to be writable.
    if role!=STAKE_ROLE && role!=SESSION_ROLE {check(36,a[4].is_writable())?;}
    // Phase 1 roles exist only before attach.
    let size=if role==0 {
        let s=a[4].try_borrow()?;
        check(G_PHASE_ORDER,s[META_OFF]==0)?;
        req_sz
    } else if role==1 || role==2 {
        let s=a[4].try_borrow()?;
        check(G_PHASE_ORDER,s[META_OFF]==0)?;
        SIZES[role]
    } else {
        SIZES[role]
    };
    if role==SESSION_ROLE {
        // The pool account stays in the list so a wrong address still fails closed. Its current root is not the pin.
        let _=pinned_pool_root(pid,&a[6])?;
        // V7 rollover: the note's own tree, any valid one (a sealed tree's ring is frozen, so its final root stays).
        check_tree(pid,&a[7],false)?;
    }
    if unsafe {a[2].owner()}==pid {
        let len=a[2].data_len();
        check(30,len<=size)?;
        if role==SESSION_ROLE {
            let (supplied,sign,recip,amount,_)=declared.unwrap();
            let d=a[2].try_borrow()?;
            // Full size: the root lives in the meta. The header copy is cleared by stamp, because bytes
            // [8..44] sit inside the receipt region that op 39 requires to be zero.
            if len==size {
                check(G_ROOT_PIN,d[META_OFF+150]==1 && d[META_OFF+4..META_OFF+40]==supplied)?;
                check(G_DECLARE,d[META_OFF+3]==sign && d[META_OFF+72..META_OFF+104]==recip && rd_u64(&d,META_OFF+106)==amount)?;
            } else {
                check(G_ROOT_PIN,len>44 && d[44]==1 && d[8..44]==supplied)?;
                check(G_DECLARE,d.len()>=HDR_END && d[HDR_SIGN]==sign && d[HDR_RECIP..HDR_RECIP+32]==recip && rd_u64(&d,HDR_AMOUNT)==amount)?;
            }
        }
        if len<size {
            let new=len+GROW.min(size-len);
            a[2].resize(new)?;
            if role==SESSION_ROLE && new==size {
                let mut root=[0u8;36];
                {
                    let d=a[2].try_borrow()?;
                    root.copy_from_slice(&d[8..44]);
                }
                stamp(&a[2],suite_id,min_queries,cfg_slots,&root,a[1].address().as_ref(),a[0].address().as_ref())?;
            }
        }
        if role!=STAKE_ROLE {
            let session=if role==SESSION_ROLE {&a[2]} else {&a[4]};
            note_tx(pid,session,a)?;
        }
        return Ok(());
    }
    check(31,unsafe {a[2].owner()}==&SYSTEM && a[2].data_len()==0)?;
    if role==SESSION_ROLE {
        let (supplied,sign,recip,amount,_)=declared.unwrap();
        let nt=a[7].try_borrow()?;
        let known=notetree_contains_root(&nt,&supplied);
        drop(nt);
        check(G_UNKNOWN_ROOT,known)?;
        let fee={let cfg=a[5].try_borrow()?;rd_u64(&cfg,CONTRIB_OFF)};
        let kind=classify(sign,&recip,a[1].address().as_ref(),a[0].address().as_ref());
        let charged=charged(kind,fee);
        // Rent is read on the relayed and fee-only paths only. P1b: a relayed session is born capped (mode 2).
        // P3b: a fee-only spend may carry the relayer's K, bounded by the same capped kmax.
        // r3 A2: `rent0` is the rent of an empty account, the least a relayed exit must leave its recipient.
        let (kmax,rent0)=if relayed_exit(kind) || kind==Kind::FeeOnly {
            let rent=Rent::get()?;
            (rent_plus_sigs(rent.try_minimum_balance(33)?,tx_cap(suite_id,2))?,rent.try_minimum_balance(0)?)
        } else {(0,0)};
        birth_ok(kind,amount,charged,kmax,rent0,&recip,a[1].address().as_ref())?;
        // V7 B2: a paused pool refuses the birth of a top-up. A top-up born earlier still grows and proves; its op 41
        // records PAUSE_REFUSED_BIT instead of paying while paused, and op 45 then returns its stake.
        if kind==Kind::TopUp {check_entry_open(&a[5])?;}
    }
    let rent=Rent::get()?;
    let short=rent.try_minimum_balance(size)?.saturating_sub(a[2].lamports());
    let mut fronted=None;
    let mut new_promise=None;
    if role==STAKE_ROLE {
        if short>0 {cpi_transfer(&a[1],&a[2],short)?;}
    } else {
        // Float keeps its rent floor. A new session also reserves the rest of the withdrawal, so a
        // second session cannot pass this check by spending the first session's promise.
        let floor=rent.try_minimum_balance(FLOAT_BYTES)?;
        if role==SESSION_ROLE {
            let rest=rest_of_session_rent(&rent)?;
            admit_new_session(&a[0],floor,short,rest)?;
            new_promise=Some(rest);
        } else {
            draw_session_reserve(&a[0],&a[4],short)?;
        }
        let after=a[0].lamports().checked_sub(short).ok_or(ProgramError::Custom(100+G_FLOAT_SHORT))?;
        fronted=Some((after,a[2].lamports().checked_add(short).ok_or(ProgramError::ArithmeticOverflow)?));
    }
    let b=[bump];
    let seeds=[Seed::from(b"r4".as_slice()),Seed::from(a[1].address().as_ref()),Seed::from(digest),Seed::from(ROLES[role]),Seed::from(b.as_slice())];
    alloc_and_assign(pid,&a[2],GROW.min(size) as u64,&seeds)?;
    // Moved after the CPIs: the float PDA is not a CPI account, so a debit before them would be seen as unbalanced.
    if let Some((after,credited))=fronted {a[0].set_lamports(after);a[2].set_lamports(credited);}
    // The session is still short of META_OFF. Hold the promise in the header until stamp moves it.
    // The admitted root sits beside it. Stamp copies that stored root, not the pool's root at the time.
    // G14/G17: whether the note was already paid when this session was born. Lateness is fixed here, so a payout
    // that lands while the session is in setup cannot make it late. Op 39 then requires the proof's nullifier to
    // be this declared one, so the bit always describes the nullifier the session can bind.
    let born_late=if let Some((_,_,_,_,nf))=declared {
        let key=Address::find_program_address(&[b"nullifier",a[6].address().as_ref(),&nf],pid).0;
        check(G_BIRTH_NULLIFIER,a[8].address()==&key)?;
        let paid=unsafe {a[8].owner()}==pid && a[8].data_len()==33 && a[8].try_borrow()?[0]==2;
        // r3 D3: a payout that lands between the payer's read and this birth costs one fee, not the stake.
        check(G_BORN_PAID,!paid)?;
        paid
    } else {false};
    if role==SESSION_ROLE {
        let (root,sign,recip,amount,nf)=declared.unwrap();
        let kind=classify(sign,&recip,a[1].address().as_ref(),a[0].address().as_ref());
        let (charged,deadline)={let cfg=a[5].try_borrow()?;(charged(kind,rd_u64(&cfg,CONTRIB_OFF)),rd_u16(&cfg,DEADLINE_OFF))};
        check(G_BAD_DEADLINE,deadline_valid(deadline))?;
        let txc=birth_tx_count(pid,a)?;
        let mut d=a[2].try_borrow_mut()?;
        if let Some(rest)=new_promise {wr_u64(&mut d,0,rest);}
        d[8..44].copy_from_slice(&root);
        d[44]=1;
        d[HDR_SIGN]=sign;
        d[HDR_RECIP..HDR_RECIP+32].copy_from_slice(&recip);
        wr_u64(&mut d,HDR_AMOUNT,amount);
        wr_u64(&mut d,HDR_CHARGED,charged);
        wr_u16(&mut d,HDR_TX,txc);
        d[HDR_NF..HDR_NF+32].copy_from_slice(&nf);
        d[HDR_LATE]=born_late as u8;
        wr_u16(&mut d,HDR_DEADLINE,deadline);
        wr_u64(&mut d,PARTIAL_FRONTED,short);
    }
    // Birth wrote its own count. Every later role counts this transaction once, and records the
    // lamports just fronted. A later grow does not reach this line, so it cannot overwrite that record with 0.
    if role!=STAKE_ROLE && role!=SESSION_ROLE {
        {let mut s=a[4].try_borrow_mut()?;wr_u64(&mut s,FRONTED_OFF+role*8,short);}
        note_tx(pid,&a[4],a)?;
    }
    Ok(())
}
fn pinned_pool_root(pid:&Address,pool:&AccountView)->Result<[u8;36],ProgramError> {
    let key=pool_pda(pid).0;
    check(G_ROOT_PIN,pool.address()==&key && unsafe {pool.owner()}==pid)?;
    let p=pool.try_borrow()?;
    check(19,p.len()==POOL_BYTES && p[0]==ACCOUNT_VERSION)?;
    let mut root=[0u8;36];
    root.copy_from_slice(&p[4..40]);
    Ok(root)
}
fn stamp(s:&AccountView,suite_id:u8,min_queries:u8,cache_slots:u16,root:&[u8;36],payer:&[u8],float:&[u8])->ProgramResult {
    let slot=Clock::get()?.slot;
    let mut d=s.try_borrow_mut()?;
    let sign=d[HDR_SIGN];
    let mut recip=[0u8;32];
    recip.copy_from_slice(&d[HDR_RECIP..HDR_RECIP+32]);
    let amount=rd_u64(&d,HDR_AMOUNT);
    let charged=rd_u64(&d,HDR_CHARGED);
    let txc=rd_u16(&d,HDR_TX);
    let mut nf=[0u8;32];
    nf.copy_from_slice(&d[HDR_NF..HDR_NF+32]);
    let late=d[HDR_LATE];
    let deadline=rd_u16(&d,HDR_DEADLINE);
    d[SETUP_END..SLOT_END].copy_from_slice(&slot.to_le_bytes());
    d[META_OFF+1]=suite_id;
    d[META_OFF+2]=min_queries;
    d[META_OFF+3]=sign;
    wr_u16(&mut d,META_OFF+104,cache_slots);
    d[META_OFF+4..META_OFF+40].copy_from_slice(root);
    d[META_OFF+72..META_OFF+104].copy_from_slice(&recip);
    wr_u64(&mut d,META_OFF+106,amount);
    d[META_OFF+150]=1;
    let promised=rd_u64(&d,0);
    wr_u64(&mut d,META_OFF+151,promised);
    wr_u64(&mut d,META_OFF+160,charged);
    wr_u16(&mut d,TX_COUNT_OFF,txc);
    d[META_OFF+40..META_OFF+72].copy_from_slice(&nf);
    d[LATE_ATTACH_OFF]=late;
    wr_u16(&mut d,DEADLINE_TAIL_OFF,deadline);
    d[LAYOUT_OFF]=SESSION_LAYOUT;
    // P1b: relayed sessions are capped from birth, so the relayer's K ceiling (fixed at birth) is the capped one.
    d[MODE_OFF]=if born_relayed(classify(sign,&recip,payer,float),amount,charged) {2} else {0};
    let session_fronted=rd_u64(&d,PARTIAL_FRONTED);
    wr_u64(&mut d,FRONTED_OFF+SESSION_ROLE*8,session_fronted);
    d[0..HDR_END].fill(0);
    wr_u64(&mut d,PARTIAL_FRONTED,0);
    Ok(())
}
/// Close one temporary account into `to`. A System-owned account is gone: closed earlier, never
/// created, or only funded by a transfer. The program cannot debit it, so it is skipped and nothing
/// is taken. Callers pin every swept address (role PDA or nullifier PDA) before this runs.
#[inline(never)]
fn sweep(pid:&Address,acc:&AccountView,to:&AccountView)->ProgramResult {
    if unsafe {acc.owner()}==&SYSTEM {return Ok(());}
    check(8,unsafe {acc.owner()}==pid)?;
    let total=to.lamports().checked_add(acc.lamports()).ok_or(ProgramError::ArithmeticOverflow)?;
    to.set_lamports(total);acc.set_lamports(0);acc.close()
}
/// Accounts: [0: pool, 1: payer/refund, 2: input, 3: progress, 4: output, 5: receipt-session,
///            6: frontier, 7: query buffer, 8: nullifier, 9: recipient, 10: System program,
///            11: float PDA, 12: notetree PDA, 13: config PDA].
/// Data: op || input SHA256 || nullifier SHA256.
/// Op 45 (reclaim) uses the same accounts; a[1] need not sign unless no session exists.
/// Lab-only (monolith; never in prod) CPI wrapper for the PG-1 rows: data = 64 || (u8 accounts || u16 len || inner data)*.
/// Each inner instruction takes the first `accounts` passed accounts; the program account may follow them.
/// Each inner instruction is a CPI into this program with every passed account and its flags. The relay also
/// signs, by seeds, for its PDA [b"lab-signer"] wherever that account is passed (a caller-signed PDA, reviewer F1).
#[cfg(feature="monolith")]
#[inline(never)]
pub fn lab_relay(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    use pinocchio::instruction::{InstructionView,InstructionAccount};
    if a.is_empty() || a.len()>16 {return Err(ProgramError::InvalidInstructionData);}
    let me=pid.clone();
    let (lab_signer,lab_bump)=Address::find_program_address(&[b"lab-signer"],&me);
    let metas:[InstructionAccount;16]=core::array::from_fn(|i| {
        let x=&a[i.min(a.len().saturating_sub(1))];
        InstructionAccount{address:x.address(),is_writable:x.is_writable(),is_signer:x.is_signer() || x.address()==&lab_signer}
    });
    let lb=[lab_bump];
    let seeds=[Seed::from(b"lab-signer".as_slice()),Seed::from(lb.as_slice())];
    let signer=[Signer::from(&seeds)];
    let views:[&AccountView;16]=core::array::from_fn(|i| &a[i.min(a.len().saturating_sub(1))]);
    let mut at=1usize;
    while at<data.len() {
        if at+3>data.len() {return Err(ProgramError::InvalidInstructionData);}
        let k=data[at] as usize;
        let n=u16::from_le_bytes([data[at+1],data[at+2]]) as usize;
        if k>a.len() || at+3+n>data.len() {return Err(ProgramError::InvalidInstructionData);}
        let ix=InstructionView{program_id:&me,data:&data[at+3..at+3+n],accounts:&metas[..k]};
        pinocchio::cpi::invoke_signed_with_bounds::<16>(&ix,&views[..k],&signer)?;
        at+=3+n;
    }
    Ok(())
}
pub fn process(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(G_WRONG_PROGRAM,pid==&PDAS.program)?;
    match data.first() {
        Some(&43) => return create(pid,a,data),
        Some(&46) => return upload(pid,a,data),
        Some(&47) => return init_config_and_float(pid,a,data),
        Some(&48) => return top_up_float(pid,a,data),
        Some(&49) => return set_float_target(pid,a,data),
        Some(&50) => return update_value_cap(pid,a,data),
        Some(&51) => return withdraw_float(pid,a,data),
        Some(&52) => return set_security_suite(pid,a,data),
        Some(&53) => return deposit(pid,a,data),
        Some(&54) => return init_pool_and_tree(pid,a,data),
        Some(&55) => return append_pending(pid,a,data),
        Some(&56) => return refund_pending(pid,a,data),
        Some(&57) => return set_paused(pid,a,data,true),
        Some(&58) => return set_paused(pid,a,data,false),
        Some(&60) => return set_contribution(pid,a,data),
        Some(&61) => return move_float(pid,a,data,61),
        Some(&62) => return move_float(pid,a,data,62),
        Some(&63) => return set_session_deadline(pid,a,data),
        Some(&65) => return open_next_tree(pid,a,data),
        Some(&66) => return set_fee_destination(pid,a,data),
        Some(&67) => return hand_over_governance(pid,a,data),
        _ => {}
    }
    // V7 7.7: op 41 alone may pass the fee wallet as a[14] (before any trailing instructions sysvar).
    let base=a.len()-trailing_ix_sysvar(a) as usize;
    let fee_acc=if base==15 && data.first()==Some(&41) {Some(&a[14])} else {None};
    check(1,data.len()==65 && (base==14 || fee_acc.is_some()))?;
    if data[0]==45 {return reclaim(pid,a,data);}
    let digest=&data[1..33];let nfhash=&data[33..65];
    check(2,a[1].is_signer() && a[1].is_writable())?;
    let pool=pool_pda(pid).0;
    check(3,a[0].address()==&pool && unsafe {a[0].owner()}==pid && a[0].is_writable())?;
    let nf=Address::find_program_address(&[b"nullifier",pool.as_ref(),nfhash],pid);
    check(4,a[8].address()==&nf.0 && a[8].is_writable())?;
    let session=pda(pid,a[1].address(),digest,b"session");
    // reviewer F3: the session role (index 3) reuses `session` instead of a second bump search.
    // reviewer F3 option (b): ops 40 and 41 never touch the input, progress, output or cache slots (a[2], a[3], a[4],
    // a[6]), so they pin only the session (a[5]) and the stake (a[7], which must be program-owned below and so needs
    // its address pinned). Ops 39, 42 and 45 use every role and keep all six. Canonical searches stay for the
    // session, the stake and the nullifier: no caller-supplied bump.
    let pin_only=data[0]==40 || data[0]==41;
    for (i,role) in ROLES.iter().enumerate() {
        if pin_only && i!=3 && i!=5 {continue;}
        let ok=if i==3 {a[i+2].address()==&session} else {a[i+2].address()==&pda(pid,a[1].address(),digest,role)};
        check(5,ok && a[i+2].is_writable())?;
    }
    // Close retries use the permanent paid tombstone even after all temporary data is gone.
    // Fronted rent returns to the Float PDA (a[11]); the payer gets back its stake (the query buffer).
    if data[0]==42 {
        check_float(pid,&a[11],true)?;
        check(6,unsafe {a[8].owner()}==pid && a[8].data_len()==33)?;
        // The tombstone names whoever paid. The other open session on this note closes here too.
        {let n=a[8].try_borrow()?;check(7,n[0]==2)?;}
        // A swept session is a retry: the bound hash left with the account. A session that is still
        // here must be attached, and the hash must be the one it bound. The tombstone may name the
        // other session that paid this note; that loser still closes.
        // The tombstone names this session but this session never finalized: it was re-created on a
        // digest that already paid. Its stake goes to the float.
        let mut facts=None;
        let mine=a[8].try_borrow()?[1..]==*session.as_ref();
        if unsafe {a[5].owner()}==pid && a[5].data_len()>0 {
            let receipt=a[5].try_borrow()?;
            check(G_CLOSE_UNBOUND,receipt.len()==SESSION_BYTES && receipt[META_OFF]==1)?;
            check(G_CLOSE_UNBOUND,&receipt[META_OFF+40..META_OFF+72]==nfhash)?;
            // This session was born after the note was paid (G14): it lost no race, so no stake back.
            facts=Some(StakeFacts {attached:true,finalized_here:receipt[META_OFF+159]==1,late:receipt[LATE_ATTACH_OFF]&LATE_BIT!=0,unpayable:false,pause_refused:false});
        }
        let forfeit=!stake_fate(42,facts,Some(Tomb {status:2,mine}));
        // Leftover promise (a session closed before attach released it) becomes free. Swept rent
        // was outstanding, so it is not added back into `reserved`.
        release_session_promise(&a[11],&a[5])?;
        // The session account is one of the swept roles. Read every fronted amount before it is closed.
        let recorded={let s=a[5].try_borrow()?;[recorded_fronted(&s,0),recorded_fronted(&s,1),recorded_fronted(&s,2),recorded_fronted(&s,3),recorded_fronted(&s,4)]};
        for i in 0..6 {
            // A System-owned role is gone, even when a transfer left lamports on it (check 5 pinned the address).
            let gone=unsafe {a[i+2].owner()}==&SYSTEM;
            if gone {continue;}
            check(8,unsafe {a[i+2].owner()}==pid)?;
            if i!=STAKE_ROLE {take_fronted(&a[11],recorded[i],a[i+2].lamports())?;}
            sweep(pid,&a[i+2],if i==STAKE_ROLE && !forfeit {&a[1]} else {&a[11]})?;
        }
        return Ok(());
    }
    // Count a successful attach, finalize, or payout. Close and reclaim do not. A reverted instruction does not either.
    if data[0]==39 || data[0]==40 || data[0]==41 {note_tx(pid,&a[5],a)?;}
    if data[0]==39 {
        check_float(pid,&a[11],true)?;
        check(9,unsafe {a[5].owner()}==pid && unsafe {a[7].owner()}==pid)?;
        let already={
            let receipt=a[5].try_borrow()?;
            check(13,receipt.len()==SESSION_BYTES)?;
            receipt[META_OFF]==1
        };
        if already {
            let receipt=a[5].try_borrow()?;
            check(14,&receipt[META_OFF+40..META_OFF+72]==nfhash)?;
            // Same "gone" test as close and sweep: System-owned, even when a transfer left lamports (check 5 pinned the address).
            for acc in &a[2..5] {
                check(14,unsafe {acc.owner()}==&SYSTEM)?;
            }
            return Ok(());
        }
        for acc in &a[2..5] {check(9,unsafe {acc.owner()}==pid)?;}
        let (root,recipient)={
            let input=a[2].try_borrow()?;
            check(10,hash(&input)==digest)?;
            let progress_bytes=a[3].try_borrow()?;
            let progress:pool_stmt::setup::Progress=pool_stmt::binwire::decode_progress(pool_stmt::wire::decode(&progress_bytes,pool_stmt::setup::PROGRESS_BYTES).map_err(|_|ProgramError::InvalidAccountData)?).map_err(|_|ProgramError::InvalidAccountData)?;
            check(11,progress.phase==8 && progress.digest==digest)?;
            let output=a[4].try_borrow()?;
            let payload=pool_stmt::wire::decode(&output,pool_stmt::streaming::SETUP_FRAME_BYTES).map_err(|_|ProgramError::InvalidAccountData)?;
            check(12,hash(payload)==progress.output_digest)?;
            let statement:pool_stmt::setup::Input=pool_stmt::binwire::decode_input(&input).map_err(|_|ProgramError::InvalidAccountData)?;
            check(17,statement.public.len()==49)?;
            let public:Vec<u32>=statement.public.iter().map(|v|v.as_canonical_u32()).collect();
            let mut root=[0u8;36];let mut n=[0u8;36];let mut c_out=[0u8;36];
            for i in 0..9 {
                root[4*i..4*i+4].copy_from_slice(&public[i].to_le_bytes());
                n[4*i..4*i+4].copy_from_slice(&public[9+i].to_le_bytes());
                c_out[4*i..4*i+4].copy_from_slice(&public[35+i].to_le_bytes());
            }
            check(18,hash(&n)==nfhash)?;
            check(20,public[18..34].iter().all(|&v|v<=65535) && public[34]==1)?;
            check(G_BAD_PUB_AMOUNT,public[44..48].iter().all(|&v|v<=65535))?;
            check(G_BAD_PUB_AMOUNT,public[48]<=1)?;
            let pub_amount=(public[44] as u64)|((public[45] as u64)<<16)|((public[46] as u64)<<32)|((public[47] as u64)<<48);
            let pub_sign=public[48] as u8;
            let pool_cap={
                let pd=a[0].try_borrow()?;
                check(19,pd.len()==POOL_BYTES && pd[0]==ACCOUNT_VERSION)?;
                rd_u64(&pd,40)
            };
            check(G_BAD_PUB_AMOUNT,pub_amount<=pool_cap)?;
            check_config(pid,&a[13],false)?;
            let mut recipient=[0u8;32];for i in 0..16 {recipient[2*i..2*i+2].copy_from_slice(&(public[18+i] as u16).to_le_bytes());}
            let mut receipt=a[5].try_borrow_mut()?;
            check(14,receipt[..SETUP_END].iter().all(|&b|b==0))?;
            let mut pinned_root=[0u8;36];
            pinned_root.copy_from_slice(&receipt[META_OFF+4..META_OFF+40]);
            check(G_ROOT_PIN,receipt[META_OFF+150]==1 && pinned_root==root)?;
            let charged=rd_u64(&receipt,META_OFF+160);
            check(G_DECLARE,receipt[META_OFF+3]==pub_sign && receipt[META_OFF+72..META_OFF+104]==recipient && rd_u64(&receipt,META_OFF+106)==pub_amount)?;
            // G17: the proof's nullifier must be the one declared at birth, where the late bit was decided.
            check(G_DECLARE,&receipt[META_OFF+40..META_OFF+72]==nfhash)?;
            // P3a fee-zero-spend at attach: no spend is free, whatever was declared.
            require_payable(classify(pub_sign,&recipient,a[1].address().as_ref(),a[11].address().as_ref()),pub_amount,charged)?;
            receipt[RECEIPTS_BYTES..SETUP_END].copy_from_slice(&output);
            receipt[META_OFF]=1;
            receipt[META_OFF+114..META_OFF+150].copy_from_slice(&c_out);
            (root,recipient)
        };
        let _=(root,recipient);
        // P1a: return input, progress and output rent to the float as free float, then release the rest of the promise.
        for (role,acc) in a[2..5].iter().enumerate() {
            let live=acc.lamports();
            let recorded={let s=a[5].try_borrow()?;recorded_fronted(&s,role)};
            take_fronted(&a[11],recorded,live)?;
            {let mut s=a[5].try_borrow_mut()?;if s.len()>=SESSION_BYTES {wr_u64(&mut s,FRONTED_OFF+role*8,0);}}
            sweep(pid,acc,&a[11])?;
        }
        release_session_promise(&a[11],&a[5])?;
        return Ok(());
    }
    check(9,unsafe {a[5].owner()}==pid && unsafe {a[7].owner()}==pid)?;
    let (_root,recipient,_min_queries,_cache_slots,pub_sign,pub_amount,c_out,charged,suite_mode)={
        let receipt=a[5].try_borrow()?;
        check(13,receipt.len()==SESSION_BYTES)?;
        let suite_id=receipt[META_OFF+1];
        let mq=receipt[META_OFF+2];
        let slots=rd_u16(&receipt,META_OFF+104);
        check(G_BAD_SUITE,valid_suite(suite_id,mq,slots))?;
        check(15,receipt[META_OFF]==1 && receipt[..(mq as usize)*32].chunks_exact(32).all(|r|r.iter().any(|&b|b!=0)))?;
        // P1b: a capped session also needs all five sealed trees.
        check(15,receipt[MODE_OFF]!=2 || receipt[CAP_BITS_OFF]==0x1f)?;
        check(18,&receipt[META_OFF+40..META_OFF+72]==nfhash)?;
        let mut root=[0u8;36];root.copy_from_slice(&receipt[META_OFF+4..META_OFF+40]);
        let mut recipient=[0u8;32];recipient.copy_from_slice(&receipt[META_OFF+72..META_OFF+104]);
        let pub_sign=receipt[META_OFF+3];
        let pub_amount=rd_u64(&receipt,META_OFF+106);
        let mut c_out=[0u8;36];c_out.copy_from_slice(&receipt[META_OFF+114..META_OFF+150]);
        let charged=rd_u64(&receipt,META_OFF+160);
        (root,recipient,mq,slots,pub_sign,pub_amount,c_out,charged,(suite_id,receipt[MODE_OFF]))
    };
    // P1a: guard 15 (every receipt set) is the whole completion check.
    // V7 rollover: op 40 accepts any valid tree (a session born before a seal still finalizes); op 41 appends the
    // change into the active tree, whichever tree the note came from.
    let tree_id=check_tree(pid,&a[12],data[0]==41)?;
    check_config(pid,&a[13],false)?;
    let pool_cap={
        let pool_data=a[0].try_borrow()?;
        check(19,pool_data.len()==POOL_BYTES && pool_data[0]==ACCOUNT_VERSION)?;
        check(G_NOT_ACTIVE_TREE,data[0]==40 || rd_u32(&pool_data,POOL_ACTIVE_OFF)==tree_id)?;
        rd_u64(&pool_data,40)
    };
    {
        let receipt=a[5].try_borrow()?;
        check(G_ROOT_PIN,receipt[META_OFF+150]==1)?;
        let created=u64::from_le_bytes(receipt[SETUP_END..SLOT_END].try_into().unwrap());
        check(G_PIN_EXPIRED,deadline_ok(Clock::get()?.slot,created,session_deadline(&receipt)?))?;
    }
    check(G_BAD_PUB_AMOUNT,pub_sign<=1 && pub_amount<=pool_cap)?;
    // P3a: every action pays the fee to the float, so a[11] is checked on every op 40/41.
    check_float(pid,&a[11],true)?;
    let kind=classify(pub_sign,&recipient,a[1].address().as_ref(),a[11].address().as_ref());
    require_payable(kind,pub_amount,charged)?;
    if kind==Kind::TopUp {
        check(G_TOPUP_RECIPIENT,a[9].address()==a[1].address())?;
    }
    if kind==Kind::FeeOnly {
        // F1: a[9] is the float itself, and every credit goes through a[11]. This replaces check 21 for this kind.
        check(G_FEE_ONLY_ACCOUNT,a[9].address()==a[11].address() && a[9].is_writable())?;
    } else {
        check(21,a[9].address().as_ref()==recipient && a[9].is_writable() && a[9].address()!=a[0].address())?;
    }
    check(22,a[10].address()==&SYSTEM)?;
    // Op 40 only marks the session. Creating the global nullifier here let a copied proof squat the note for an hour.
    if data[0]==40 {
        if unsafe {a[8].owner()}==pid && a[8].data_len()==33 {
            let n=a[8].try_borrow()?;
            check(24,n[0]!=2)?;
        }
        {
            let mut receipt=a[5].try_borrow_mut()?;
            receipt[META_OFF+159]=1;
        }
        return Ok(());
    }
    check(G_NOT_FINALIZED,a[5].try_borrow()?[META_OFF+159]==1)?;
    // V7 B2 (reviewer design review, coordinator 12-10): a top-up born before the pause would pay new value in here. While
    // paused, op 41 on a top-up moves nothing: it records the refusal in the session and returns Ok, and op 45
    // returns the stake on that record (`stake_fate`). The record is final: no later op 41 on this session pays,
    // paused or not. A session that already paid is not recorded (V7-B2-L1). Exits (sign 0) never take this branch.
    // Only a finalized session gets here, and op 40 never finalizes a session whose note is already paid (check 24),
    // so the record cannot undo a late-birth forfeit.
    check(G_PAUSE_REFUSED,a[5].try_borrow()?[LATE_ATTACH_OFF]&PAUSE_REFUSED_BIT==0)?;
    if kind==Kind::TopUp && paused(&a[13].try_borrow()?) {
        // V7-B2-L1: a retry on a session that already paid is the idempotent Ok of the unpaused path (checks 23 and 24
        // below, status 2): a[8] (check 4) is program-owned, 33 bytes, status 2 and names this session. No record.
        if unsafe {a[8].owner()}==pid && a[8].data_len()==33 {
            let n=a[8].try_borrow()?;
            if n[0]==2 && n[1..]==*session.as_ref() {return Ok(());}
        }
        a[5].try_borrow_mut()?[LATE_ATTACH_OFF]|=PAUSE_REFUSED_BIT;
        return Ok(());
    }
    // r3 D1: the bound recipient (check 21) is owned by this program, so no payout can credit it. Op 41 does not
    // fail and pays nothing: it records the fact in the session, inside the deadline checked above, and op 45
    // returns the stake on that record. The record stays if the account goes back to System afterwards.
    if kind!=Kind::FeeOnly && unsafe {a[9].owner()}==pid {
        a[5].try_borrow_mut()?[LATE_ATTACH_OFF]|=UNPAYABLE_BIT;
        return Ok(());
    }
    let mut funded=0u64;
    if a[8].data_len()==0 && unsafe {a[8].owner()}==&SYSTEM {
        // T21 rule A: transfer the shortfall + Allocate + Assign, never CreateAccount. Anyone can read N from the
        // uploaded input and pre-fund this address; with CreateAccount that would block the note's withdrawal forever.
        // The account is created in the same instruction as the payment, so a failed payout leaves no tombstone.
        let bump=[nf.1];let seeds=[Seed::from(b"nullifier".as_slice()),Seed::from(pool.as_ref()),Seed::from(nfhash),Seed::from(bump.as_slice())];
        let short=Rent::get()?.try_minimum_balance(33)?.saturating_sub(a[8].lamports());
        if short>0 {cpi_transfer(&a[1],&a[8],short)?;funded=short;}
        alloc_and_assign(pid,&a[8],33,&seeds)?;
        let mut n=a[8].try_borrow_mut()?;n[0]=1;n[1..].copy_from_slice(session.as_ref());
    }
    check(23,unsafe {a[8].owner()}==pid && a[8].data_len()==33)?;
    let mut nullifier=a[8].try_borrow_mut()?;
    check(24,nullifier[1..]==*session.as_ref())?;
    check(25,nullifier[0]==1 || nullifier[0]==2)?;
    if data[0]==41 && nullifier[0]==1 {
        let txc={let r=a[5].try_borrow()?;rd_u16(&r,TX_COUNT_OFF)};
        let cap=tx_cap(suite_mode.0,suite_mode.1);
        let k=match kind {
            Kind::RelayedExit=>{
                let k=payout_k(funded,txc,cap)?;
                check(G_EXIT_COST,covers_k(pub_amount,k,charged)?)?;
                k
            }
            // Fee-only: real K, clamped by `split` to what the amount leaves after the fee (0 when direct).
            Kind::FeeOnly=>payout_k(funded,txc,cap)?,
            _=>0,
        };
        let sp=split(kind,pub_amount,charged,k)?;
        // V7 7.7: the fee goes to Config's fee wallet (a[14], checked against Config) or, with none set, the Float.
        let sink=fee_sink(&a[13],fee_acc,sp.to_float)?;
        let fee_to=sink.unwrap_or(&a[11]);
        if kind==Kind::TopUp {
            // Both System transfers come before any direct lamport edit in this instruction.
            if sp.pool_in>0 {
                check_value_cap(&a[0],&a[13],sp.pool_in)?;
                cpi_transfer(&a[1],&a[0],sp.pool_in)?;
                credit_tracked(&a[0],sp.pool_in)?;
            }
            if sp.to_float>0 {cpi_transfer(&a[1],fee_to,sp.to_float)?;}
        } else {
            let pool_min=Rent::get()?.try_minimum_balance(POOL_BYTES)?;
            let pool_after=a[0].lamports().checked_sub(sp.pool_out).ok_or(ProgramError::InsufficientFunds)?;
            if pool_after<pool_min {return Err(ProgramError::InsufficientFunds);}
            a[0].set_lamports(pool_after);
            if sp.to_recipient>0 {a[9].set_lamports(a[9].lamports().checked_add(sp.to_recipient).ok_or(ProgramError::ArithmeticOverflow)?);}
            // RelayedExit and FeeOnly name a recipient other than the payer, so a[1] is a separate account here.
            if sp.to_payer>0 {a[1].set_lamports(a[1].lamports().checked_add(sp.to_payer).ok_or(ProgramError::ArithmeticOverflow)?);}
            if sp.to_float>0 {fee_to.set_lamports(fee_to.lamports().checked_add(sp.to_float).ok_or(ProgramError::ArithmeticOverflow)?);}
            debit_tracked(&a[0],sp.pool_out)?;
        }
        if sp.to_float>0 && sink.is_none() {
            let mut f=a[11].try_borrow_mut()?;
            let c=rd_u64(&f,FLOAT_CONTRIB_OFF);
            wr_u64(&mut f,FLOAT_CONTRIB_OFF,c.checked_add(sp.to_float).ok_or(ProgramError::ArithmeticOverflow)?);
        }
        let k=sp.to_payer;
        {
            let mut nt=a[12].try_borrow_mut()?;
            let mut pool_data=a[0].try_borrow_mut()?;
            notetree_append(&mut nt,&mut pool_data,&c_out)?;
        }
        nullifier[0]=2;
        set_payout_return(txc,k);
    }
    Ok(())
}
/// The nullifier an attached session stored. None before attach, and on a session that never reached full size.
fn bound_nullifier(session:&[u8])->Option<[u8;32]> {
    if session.len()!=SESSION_BYTES || session[META_OFF]!=1 {return None;}
    let mut n=[0u8;32];
    n.copy_from_slice(&session[META_OFF+40..META_OFF+72]);
    Some(n)
}
/// The nullifier hash a session declared at birth: the partial header before stamp, meta [40..72] after it.
fn declared_nullifier(session:&[u8])->Option<[u8;32]> {
    let off=if session.len()==SESSION_BYTES {META_OFF+40} else if session.len()>=HDR_END {HDR_NF} else {return None;};
    let mut n=[0u8;32];
    n.copy_from_slice(&session[off..off+32]);
    Some(n)
}
/// What decides the stake (role 5), read by the handler. `None` session: none is left (swept, or never full).
#[derive(Clone,Copy)]
struct StakeFacts {attached:bool,finalized_here:bool,late:bool,unpayable:bool,pause_refused:bool}
/// The nullifier tombstone: status (1 reserve, 2 paid) and whether it names this session.
#[derive(Clone,Copy)]
struct Tomb {status:u8,mine:bool}
/// G14/G18: an attached session whose note another session reserved or paid lost a race.
fn lost_race(s:Option<StakeFacts>,t:Option<Tomb>)->bool {
    matches!((s,t),(Some(s),Some(t)) if s.attached && !t.mine && (t.status==1 || t.status==2))
}
/// B-10 pure core, DESIGN 5.0a: `true` when the stake goes back to the payer, `false` when it goes to the float.
/// Close (op 42) runs only on a paid tombstone (guards 6, 7) and an attached session (G_CLOSE_UNBOUND).
fn stake_fate(op:u8,s:Option<StakeFacts>,t:Option<Tomb>)->bool {
    let Some(f)=s else {return true};
    if op==42 {return !f.late && (f.finalized_here || !t.is_some_and(|t|t.mine));}
    let paid_here=t.is_some_and(|t|t.mine && t.status==2) && f.attached && f.finalized_here;
    // r3 D1: finalized in time, and op 41 recorded that the bound recipient was owned by this program.
    // V7 B2: finalized, and op 41 recorded that a pause refused this top-up's payout. The user does not pay for it.
    paid_here || (lost_race(s,t) && !f.late) || (f.finalized_here && f.unpayable) || (f.finalized_here && f.pause_refused)
}
/// Op 45, anyone: a session past its deadline. Float-funded accounts return to the float. An unpaid session forfeits
/// the stake. A paid session (nullifier status 2) returns the stake to the payer and leaves the nullifier in place.
/// With no session at all only the payer's own stake can exist, and only the payer, signing, may take it back.
#[inline(never)]
fn reclaim(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    let digest=&data[1..33];let nfhash=&data[33..65];
    let pool=pool_pda(pid).0;
    check(3,a[0].address()==&pool && unsafe {a[0].owner()}==pid && a[0].is_writable())?;
    check(4,a[8].address()==&Address::find_program_address(&[b"nullifier",pool.as_ref(),nfhash],pid).0 && a[8].is_writable())?;
    for (i,role) in ROLES.iter().enumerate() {
        check(5,a[i+2].address()==&pda(pid,a[1].address(),digest,role) && a[i+2].is_writable())?;
    }
    check_float(pid,&a[11],true)?;
    let s=&a[2+SESSION_ROLE];
    if unsafe {s.owner()}!=pid {
        check(33,a[1].is_signer() && a[1].is_writable())?;
        return sweep(pid,&a[2+STAKE_ROLE],&a[1]);
    }
    // A session still short of full size has no slot yet. The client creates and grows it in one transaction, so a
    // partial session is abandoned and anyone may sweep it at once (no other role can exist without a full session).
    // G19: every session carries the hash it declared at birth (the partial header, then meta [40..72] from full
    // size on, which op 39 keeps equal to the bound hash). The caller's hash must be that one, so with check 4 a[8]
    // is the declared nullifier in every branch, and a wrong hash cannot pick which tombstone decides the stake.
    let bound_flag={
        let sbytes=s.try_borrow()?;
        if let Some(n)=declared_nullifier(&sbytes) {check(G_RECLAIM_DECLARED,n==*nfhash)?;}
        bound_nullifier(&sbytes).is_some()
    };
    // A note already taken by another session is not this payer's timeout. The stake comes back now.
    // Status 1 is included so a later split of reserve and pay cannot burn the loser.
    // G18: only an attached session lost a race. Birth accepts any declared hash, and nothing ties it to an input
    // before op 39, so an unattached session reclaims only after the deadline or with its payer's signature.
    let tomb=if unsafe {a[8].owner()}==pid && a[8].data_len()==33 {
        let n=a[8].try_borrow()?;
        Some(Tomb {status:n[0],mine:n[1..]==*s.address().as_ref()})
    } else {None};
    // Only the session that finalized and paid this nullifier gets its stake back for it. A session
    // re-created on the same digest has the same address, but op 40 refuses to finalize it.
    // G14: a session born after the note was paid lost no race. It may still be swept at once.
    // r3 D1: `unpayable` is what op 41 recorded, not what a[9] looks like now, so nobody can change it after the fact.
    let facts={let sb=s.try_borrow()?;let full=sb.len()==SESSION_BYTES;
        Some(StakeFacts {attached:bound_flag,finalized_here:full && sb[META_OFF+159]==1,
            late:full && sb[LATE_ATTACH_OFF]&LATE_BIT!=0,unpayable:full && sb[LATE_ATTACH_OFF]&UNPAYABLE_BIT!=0,
            pause_refused:full && sb[LATE_ATTACH_OFF]&PAUSE_REFUSED_BIT!=0})};
    let lost_race=lost_race(facts,tomb);
    if s.data_len()==SESSION_BYTES && !lost_race {
        let (created,d)={let sb=s.try_borrow()?;(u64::from_le_bytes(sb[SETUP_END..SLOT_END].try_into().unwrap()),session_deadline(&sb)?)};
        let expired=!deadline_ok(Clock::get()?.slot,created,d);
        if !expired {check(G_RECLAIM_EARLY,a[1].is_signer())?;}
    }
    release_session_promise(&a[11],s)?;
    let return_stake=stake_fate(45,facts,tomb);
    // A paid tombstone stays, whoever reclaims.
    if let Some(t)=tomb {if t.mine && t.status!=2 {sweep(pid,&a[8],&a[11])?;}}
    // Same as close: the session is in this list, so its fronted table has to be copied first.
    let recorded={let sb=a[5].try_borrow()?;[recorded_fronted(&sb,0),recorded_fronted(&sb,1),recorded_fronted(&sb,2),recorded_fronted(&sb,3),recorded_fronted(&sb,4)]};
    for i in 0..6 {
        let gone=a[i+2].lamports()==0 && a[i+2].data_len()==0 && unsafe {a[i+2].owner()}==&SYSTEM;
        if gone {continue;}
        if i==STAKE_ROLE && return_stake {
            check(33,a[1].is_writable())?;
            sweep(pid,&a[i+2],&a[1])?;
            continue;
        }
        // The stake was the payer's, never outstanding. Every other role was fronted by the float.
        if i!=STAKE_ROLE && unsafe {a[i+2].owner()}==pid {take_fronted(&a[11],recorded[i],a[i+2].lamports())?;}
        sweep(pid,&a[i+2],&a[11])?;
    }
    Ok(())
}
/// T21 production session access, shared by setup (ops 30-36) and queries (ops 20-22): the payer signs, and every
/// session-family account is this payer's PDA for this input digest and owned by the program.
/// When `bumps` is provided (one bump per account), uses `create_program_address` (saving ~20k CU on queries;
/// non-canonical bumps cannot be owned by `pid` because `create` only initializes canonical `find_program_address` PDAs).
pub fn policy(pid:&Address,payer:&AccountView,digest:&[u8],accs:&[(&AccountView,usize)])->ProgramResult {
    policy_with_bumps(pid,payer,digest,accs,&[])
}
pub fn policy_with_bumps(pid:&Address,payer:&AccountView,digest:&[u8],accs:&[(&AccountView,usize)],bumps:&[u8])->ProgramResult {
    check(45,payer.is_signer())?;
    check(44,digest.len()==32)?;
    let fast=bumps.len()==accs.len();
    for (idx,(acc,role)) in accs.iter().enumerate() {
        let expected=if fast {
            let b=[bumps[idx]];
            Address::create_program_address(&[b"r4",payer.address().as_ref(),digest,ROLES[*role],&b],pid).map_err(|_|ProgramError::Custom(144))?
        } else {
            pda(pid,payer.address(),digest,ROLES[*role])
        };
        check(44,acc.address()==&expected && unsafe {acc.owner()}==pid)?;
    }
    Ok(())
}
/// Op 46, upload. Accounts: payer (signer), target PDA (input or query buffer), progress PDA, session PDA (writable).
/// Data: 46 || input SHA256 || role u8 || offset u32 LE || bytes.
/// Input (role 0): write-once. A byte range is accepted if it equals what is stored (a resend: no change, allowed even
/// after the freeze) or if every stored byte in it is still zero; nothing can reset it, and it freezes once setup has
/// written progress. Query buffer (role 5): the payer rewrites it for each query; queries check its frame.
#[inline(never)]
fn upload(pid:&Address,a:&[AccountView],data:&[u8])->ProgramResult {
    check(37,data.len()>38 && account_len(a,4))?;
    let digest=&data[1..33];let role=data[33] as usize;
    let offset=u32::from_le_bytes(data[34..38].try_into().unwrap()) as usize;let bytes=&data[38..];
    check(38,role==0 || role==STAKE_ROLE)?;
    check(2,a[0].is_signer())?;
    check(39,a[1].address()==&pda(pid,a[0].address(),digest,ROLES[role]) && unsafe {a[1].owner()}==pid && a[1].is_writable())?;
    check(40,a[2].address()==&pda(pid,a[0].address(),digest,ROLES[1]))?;
    check(37,a[3].address()==&pda(pid,a[0].address(),digest,ROLES[SESSION_ROLE]) && unsafe {a[3].owner()}==pid && a[3].is_writable())?;
    {
        let mut d=a[1].try_borrow_mut()?;
        let end=offset.checked_add(bytes.len()).ok_or(ProgramError::ArithmeticOverflow)?;
        check(41,end<=d.len())?;
        let region=&mut d[offset..end];
        // An identical resend is free: it does not count, so it cannot raise the reimbursement.
        if region==bytes {return Ok(());}
        if role==STAKE_ROLE {
            let s=a[3].try_borrow()?;
            check(G_SEALED,s.len()==SESSION_BYTES && s[CAP_BITS_OFF]==0)?;
        }
        if role==0 {
            let started=unsafe {a[2].owner()}==pid && a[2].try_borrow()?.iter().any(|&b|b!=0);
            check(42,!started)?;
            check(43,region.iter().all(|&b|b==0))?;
        }
        region.copy_from_slice(bytes);
    }
    note_tx(pid,&a[3],a)?;
    Ok(())
}

#[cfg(test)]
mod f3b_tests {
    use super::*;
    /// F3b word compare: two signers that share the first 8 bytes are still two; a repeat is one.
    #[test]
    fn remember_signer_pins() {
        let mut keys=[[0u8;32];16];let mut n=0usize;
        let a=[7u8;32];let mut b=[7u8;32];b[31]=8;let mut c=[7u8;32];c[0]=9;
        for k in [&a,&b,&a,&c,&b] {remember_signer(&mut keys,&mut n,k).unwrap();}
        assert_eq!(n,3);
        for i in 0..13u8 {let mut k=[0xEEu8;32];k[20]=i;remember_signer(&mut keys,&mut n,&k).unwrap();}
        assert_eq!(n,16);
        assert!(remember_signer(&mut keys,&mut n,&[0x55u8;32]).is_err());
        assert!(remember_signer(&mut keys,&mut n,&a).is_ok());
    }
}
#[cfg(test)]
mod p0_tests {
    //! Freeze 2 P0: pins the money math of 6e6efff. Each reference is written in i128 from the formula,
    //! so an overflow shows up as an error case, never as a silent wrap.
    use super::*;
    const V:[u64;9]=[0,1,4_999,5_000,100_000,1_120_560,1_600_560,u64::MAX-1,u64::MAX];
    const T:[u16;7]=[0,1,3,4,5,383,u16::MAX];
    const MAX:i128=u64::MAX as i128;
    // P3a replaced `birth_charged`, `birth_check` and the old `require_payable` (zero exemption); see p3a_tests.
    #[test] fn rent_plus_sigs_pins() {
        for &r in &V { for &t in &T {
            let w=r as i128+5_000*t as i128;
            assert_eq!(rent_plus_sigs(r,t).ok(),(w<=MAX).then_some(w as u64));
        }}
        // kmax at 33-byte rent 1,120,560: cached T192 cap 384, T128 cap 272; full-path T192 500, T128 360.
        assert_eq!(rent_plus_sigs(1_120_560,CAP_TX_T192).unwrap(),3_040_560);
        assert_eq!(rent_plus_sigs(1_120_560,CAP_TX_T128).unwrap(),2_480_560);
        assert_eq!(rent_plus_sigs(1_120_560,CAP_TX_FULL_T192).unwrap(),3_620_560);
        assert_eq!(rent_plus_sigs(1_120_560,CAP_TX_FULL_T128).unwrap(),2_920_560);
    }
    /// P1a tx-cap-suite4: birth and payout share `tx_cap`; suite 4 gets the T192 full-path cap (not T128's, as before).
    #[test] fn tx_cap_pins() {
        for suite in 0..=255u8 { for mode in 0..=255u8 {
            let want=match (suite,mode) {(SUITE_T192_NC,0|1)=>500,(SUITE_T128_NC,0|1)=>360,(SUITE_T192_NC,2)=>96,(SUITE_T128_NC,2)=>72,_=>0};
            assert_eq!(tx_cap(suite,mode),want,"suite {suite} mode {mode}");
        }}
    }
    #[test] fn payout_pins() {
        for &f in &V { for &t in &T { for &cap in &[CAP_TX_T128,CAP_TX_T192] {
            let w=f as i128+5_000*(t.saturating_add(1).min(cap)) as i128;
            assert_eq!(payout_k(f,t,cap).ok(),(w<=MAX).then_some(w as u64));
        }}}
        assert_eq!(payout_k(1_120_560,u16::MAX,CAP_TX_T192).unwrap(),3_040_560);
        assert_eq!(payout_k(0,0,CAP_TX_T192).unwrap(),5_000);
        for &a in &V { for &c in &V { for &k in &V {
            let w=a as i128-c as i128-k as i128;
            assert_eq!(payout_to_recipient(a,c,k).ok(),(a>=c && w>=0).then_some(w as u64));
            assert_eq!(covers_k(a,k,c).ok(),(k as i128+c as i128<=MAX).then_some(a as i128>=k as i128+c as i128));
        }}}
    }
    #[test] fn deposit_pins() {
        for &b in &V { for &c in &V { for &k in &V {
            let got=append_split(b,c,k);
            if k>b {assert_eq!(got,Err(ProgramError::Custom(100+G_DEPOSIT_RELAY)));} else {assert_eq!(got,Ok((k,c,b-k)));}
        }}}
        for &c in &V { for &b in &V { for &r in &V { for &s in &V {
            let cb=c as i128+b as i128;
            let ok=cb<=MAX && cb-r as i128>=0 && cb-r as i128-s as i128>=0 && r as i128+s as i128<=MAX;
            assert_eq!(refund_split(c,b,r,s).ok(),ok.then(||((cb-r as i128-s as i128) as u64,r+s)));
        }}}}
        // deposit_k caps at MAX_DEPOSIT_TX = 4 signature units; the op-53 ceiling equals deposit_k at 4.
        for &r in &[0u64,1_120_560] {
            for &t in &T {assert_eq!(deposit_k(r,t).unwrap(),r+5_000*u64::from(t.min(4)));}
            assert_eq!(rent_plus_sigs(r,MAX_DEPOSIT_TX).unwrap(),deposit_k(r,u16::MAX).unwrap());
        }
    }
}

#[cfg(test)]
mod p3a_tests {
    //! Freeze 2 P3a: fee once per note action (DESIGN 3.3). References are written in i128 from the table.
    use super::*;
    const V:[u64;9]=[0,1,4_999,5_000,100_000,1_120_560,1_600_560,u64::MAX-1,u64::MAX];
    const MAX:i128=u64::MAX as i128;
    const KINDS:[Kind;4]=[Kind::TopUp,Kind::DirectExit,Kind::RelayedExit,Kind::FeeOnly];
    fn e(r:ProgramResult)->Option<u32> {match r {Ok(())=>None,Err(ProgramError::Custom(c))=>Some(c),Err(x)=>panic!("{x:?}")}}
    #[test] fn classify_pins() {
        let (p,q,f)=([1u8;32],[2u8;32],[3u8;32]);
        for s in 0..=255u8 { for r in [&p,&q,&f] {
            let want=if s==1 {Kind::TopUp} else if r==&f {Kind::FeeOnly} else if r==&p {Kind::DirectExit} else {Kind::RelayedExit};
            assert_eq!(classify(s,r,&p,&f),want);
        }}
        assert!(relayed_exit(Kind::RelayedExit));
        for k in [Kind::TopUp,Kind::DirectExit,Kind::FeeOnly] {assert!(!relayed_exit(k));}
    }
    #[test] fn charged_pins() {
        for k in KINDS { for &c in &V {assert_eq!(charged(k,c),c);} }
    }
    #[test] fn payable_pins() {
        for &a in &V { for &c in &V {
            let top=if a as i128+c as i128>MAX {None} else {Some(if a as i128+c as i128>0 {None} else {Some(100+G_ZERO_SPEND)})};
            match top {None=>assert_eq!(require_payable(Kind::TopUp,a,c),Err(ProgramError::ArithmeticOverflow)),Some(w)=>assert_eq!(e(require_payable(Kind::TopUp,a,c)),w)}
            for k in [Kind::DirectExit,Kind::RelayedExit,Kind::FeeOnly] {
                let w=if a==0 {Some(100+G_ZERO_SPEND)} else if a<c {Some(100+G_BELOW_MIN_EXIT)} else {None};
                assert_eq!(e(require_payable(k,a,c)),w);
            }
        }}
    }
    #[test] fn birth_pins() {
        let (p,q)=([1u8;32],[2u8;32]);
        for &a in &V { for &c in &V { for &k in &V {
            // TopUp: recipient must be the payer (L7), then a + c > 0.
            assert_eq!(e(birth_ok(Kind::TopUp,a.min(1),c.min(1),k,0,&q,&p)),Some(100+G_TOPUP_RECIPIENT));
            if a as i128+c as i128<=MAX {
                assert_eq!(e(birth_ok(Kind::TopUp,a,c,k,0,&p,&p)),if a as i128+c as i128>0 {None} else {Some(100+G_ZERO_SPEND)});
            }
            assert_eq!(e(birth_ok(Kind::DirectExit,a,c,k,0,&p,&p)),if a==0 {Some(100+G_ZERO_SPEND)} else if a<c {Some(100+G_BELOW_MIN_EXIT)} else {None});
            let r=birth_ok(Kind::RelayedExit,a,c,k,0,&q,&p);
            if a==0 {assert_eq!(e(r),Some(100+G_ZERO_SPEND));}
            else if k as i128+c as i128>MAX {assert_eq!(r,Err(ProgramError::ArithmeticOverflow));}
            else {assert_eq!(e(r),if a as i128>=k as i128+c as i128 {None} else {Some(100+G_EXIT_COST)});}
            // r3 A2: a relayed exit also leaves rent0 for the recipient. Only that kind reads rent0.
            for &r0 in &[1u64,890_880,u64::MAX] {
                let r=birth_ok(Kind::RelayedExit,a,c,k,r0,&q,&p);
                if a==0 {assert_eq!(e(r),Some(100+G_ZERO_SPEND));}
                else if k as i128+c as i128>MAX {assert_eq!(r,Err(ProgramError::ArithmeticOverflow));}
                else if (a as i128)<k as i128+c as i128 {assert_eq!(e(r),Some(100+G_EXIT_COST));}
                else if k as i128+r0 as i128>MAX || k as i128+r0 as i128+c as i128>MAX {assert_eq!(r,Err(ProgramError::ArithmeticOverflow));}
                else {assert_eq!(e(r),if a as i128>=k as i128+c as i128+r0 as i128 {None} else {Some(100+G_EXIT_RENT)});}
                assert_eq!(birth_ok(Kind::DirectExit,a,c,k,r0,&p,&p),birth_ok(Kind::DirectExit,a,c,k,0,&p,&p));
                assert_eq!(birth_ok(Kind::FeeOnly,a,c,k,r0,&q,&p),birth_ok(Kind::FeeOnly,a,c,k,0,&q,&p));
            }
            assert_eq!(e(birth_ok(Kind::RelayedExit,1_700_560+890_879,5_000,1_695_560,890_880,&q,&p)),Some(100+G_EXIT_RENT));
            assert_eq!(e(birth_ok(Kind::RelayedExit,1_700_560+890_880,5_000,1_695_560,890_880,&q,&p)),None);
            // P3b fee-only: charged <= amount <= charged + kmax.
            let f=birth_ok(Kind::FeeOnly,a,c,k,0,&q,&p);
            if a==0 {assert_eq!(e(f),Some(100+G_ZERO_SPEND));}
            else if a<c {assert_eq!(e(f),Some(100+G_FEE_ONLY_RANGE));}
            else if c as i128+k as i128>MAX {assert_eq!(f,Err(ProgramError::ArithmeticOverflow));}
            else {assert_eq!(e(f),if a as i128<=c as i128+k as i128 {None} else {Some(100+G_FEE_ONLY_RANGE)});}
        }}}
    }
    #[test] fn born_relayed_pins() {
        for &a in &V { for &c in &V {
            for k in KINDS {assert_eq!(born_relayed(k,a,c),k==Kind::RelayedExit || (k==Kind::FeeOnly && a>c));}
        }}
    }
    #[test] fn split_pins() {
        for &a in &V { for &c in &V { for &k in &V {
            let (ai,ci,ki)=(a as i128,c as i128,k as i128);
            let top=split(Kind::TopUp,a,c,k);
            if ai+ci>MAX {assert_eq!(top,Err(ProgramError::ArithmeticOverflow));}
            else {assert_eq!(top,Ok(Split {pool_in:a,payer_out:a+c,to_float:c,..Split::default()}));}
            let d=split(Kind::DirectExit,a,c,k);
            if a<c {assert!(d.is_err());} else {assert_eq!(d,Ok(Split {pool_out:a,to_recipient:a-c,to_float:c,..Split::default()}));}
            let r=split(Kind::RelayedExit,a,c,k);
            if ai-ci-ki<0 {assert!(r.is_err());} else {assert_eq!(r,Ok(Split {pool_out:a,to_recipient:a-c-k,to_payer:k,to_float:c,..Split::default()}));}
            let f=split(Kind::FeeOnly,a,c,k);
            if a<c {assert!(f.is_err());} else {
                let tp=k.min(a-c);
                assert_eq!(f,Ok(Split {pool_out:a,to_payer:tp,to_float:a-tp,..Split::default()}));
            }
            // Conservation: what leaves the pool or the payer arrives somewhere, exactly.
            for x in [top,d,r,f].into_iter().flatten() {
                assert_eq!(x.pool_out as i128+x.payer_out as i128,x.to_recipient as i128+x.to_payer as i128+x.to_float as i128+x.pool_in as i128);
            }
        }}}
    }
}

#[cfg(test)]
mod p2_tests {
    //! Freeze 2 P2: layout offsets (expected values written out independently) and the deadline rules.
    use super::*;
    #[test] fn layout_pins() {
        assert_eq!((CONFIG_BYTES,CONFIG_VERSION,DEADLINE_OFF,PENDING_DEADLINE_OFF,PENDING_DEADLINE_ETA_OFF,CONFIG_RESERVED_OFF),(256,2,168,170,172,180));
        assert_eq!((RECEIPTS_BYTES,SETUP_END,META_OFF,SESSION_BYTES),(1_344,14_272,14_280,14_496));
        assert_eq!((TX_COUNT_OFF,LATE_ATTACH_OFF,CAP_BITS_OFF,MODE_OFF,DEADLINE_TAIL_OFF,LAYOUT_OFF,FRONTED_OFF),(14_448,14_450,14_451,14_452,14_453,14_455,14_456));
        assert_eq!((HDR_LATE,HDR_DEADLINE,HDR_END,PARTIAL_FRONTED),(128,129,131,131));
        assert_eq!((DEADLINE_MIN_SLOTS,DEADLINE_MAX_SLOTS,SESSION_LAYOUT),(750,9_000,2));
    }
    #[test] fn deadline_valid_pins() {
        for d in 0..=u16::MAX {assert_eq!(deadline_valid(d),(750..=9_000).contains(&d),"{d}");}
    }
    #[test] fn deadline_ok_pins() {
        for &c in &[0u64,100,u64::MAX-10,u64::MAX] { for &d in &[750u16,9_000] {
            let end=c as u128+d as u128;
            for &n in &[0u64,c,c.saturating_add(u64::from(d)),c.saturating_add(u64::from(d)).saturating_add(1),u64::MAX] {
                assert_eq!(deadline_ok(n,c,d),(n as u128)<=end.min(u64::MAX as u128),"{n} {c} {d}");
            }
        }}
        assert!(deadline_ok(100+9_000,100,9_000));assert!(!deadline_ok(100+9_001,100,9_000));
        assert!(deadline_ok(100+750,100,750));assert!(!deadline_ok(100+751,100,750));
    }
    fn code(r:Result<(u16,u16,i64),ProgramError>)->Result<(u16,u16,i64),u32> {r.map_err(|e| match e {ProgramError::Custom(c)=>c,x=>panic!("{x:?}")})}
    #[test] fn deadline_change_pins() {
        let now=1_800_000_000i64;let t=CAP_TIMELOCK_SECS;
        // Schedule: both directions wait; bounds at the proposal; any pending is replaced.
        for &new in &[749u16,750,751,8_999,9_000,9_001,0,u16::MAX] {
            for &(cur,pend,eta) in &[(9_000u16,0u16,0i64),(750,9_000,now-5)] {
                let want=if (750..=9_000).contains(&new) {Ok((cur,new,now+t))} else {Err(100+G_BAD_DEADLINE)};
                assert_eq!(code(deadline_change(0,cur,pend,eta,new,now)),want,"schedule {new}");
            }
        }
        // Activate: needs the matching pending value and a passed eta.
        assert_eq!(code(deadline_change(1,9_000,750,now,750,now)),Ok((750,0,0)));
        assert_eq!(code(deadline_change(1,750,9_000,now,9_000,now+1)),Ok((9_000,0,0)));
        assert_eq!(code(deadline_change(1,9_000,750,now,750,now-1)),Err(100+G_TIMELOCK_ACTIVE));
        assert_eq!(code(deadline_change(1,9_000,750,now,751,now)),Err(100+G_NO_PENDING_CAP));
        assert_eq!(code(deadline_change(1,9_000,0,0,0,now)),Err(100+G_NO_PENDING_CAP));
        assert_eq!(code(deadline_change(1,9_000,750,0,750,now)),Err(100+G_NO_PENDING_CAP));
        // Bounds again at activation (a pending value can only be out of range if the layout was corrupted).
        assert_eq!(code(deadline_change(1,9_000,749,now,749,now)),Err(100+G_BAD_DEADLINE));
        assert_eq!(code(deadline_change(1,9_000,9_001,now,9_001,now)),Err(100+G_BAD_DEADLINE));
        // Cancel clears; an unknown action is refused.
        assert_eq!(code(deadline_change(2,9_000,750,now,0,now)),Ok((9_000,0,0)));
        assert_eq!(code(deadline_change(3,9_000,0,0,750,now)),Err(100+G_BAD_GOV_DATA));
        // Overflow of the eta is an error, never a wrap.
        assert_eq!(deadline_change(0,9_000,0,0,750,i64::MAX),Err(ProgramError::ArithmeticOverflow));
    }
    #[test] fn session_tail_pins() {
        let mut s=alloc::vec![0u8;SESSION_BYTES];
        assert_eq!(session_deadline(&s),Err(ProgramError::Custom(100+G_SESSION_LAYOUT)));
        s[LAYOUT_OFF]=2;wr_u16(&mut s,DEADLINE_TAIL_OFF,750);
        for m in 0..=255u8 {s[MODE_OFF]=m;assert_eq!(session_deadline(&s).ok(),(m<=2).then_some(750),"mode {m}");}
        s[MODE_OFF]=2;s[CAP_BITS_OFF]=0x1f;assert_eq!(session_deadline(&s),Ok(750),"cap bits do not touch the deadline");
        for v in [0u8,1,3,255] {s[LAYOUT_OFF]=v;assert_eq!(session_deadline(&s),Err(ProgramError::Custom(100+G_SESSION_LAYOUT)));}
        s[LAYOUT_OFF]=2;assert_eq!(session_deadline(&s[..SESSION_BYTES-1]),Err(ProgramError::Custom(100+G_SESSION_LAYOUT)));
    }
}
#[cfg(test)]
mod b10_tests {
    //! B-10: the pure stake and float transitions. `stake_fate_pins` is DESIGN 5.0a row by row; the float
    //! transitions are checked against an independent model in i128 over fixed edges and pseudo-random inputs.
    use super::*;
    const F:Option<StakeFacts>=None;
    fn f(attached:bool,finalized_here:bool,late:bool)->Option<StakeFacts> {Some(StakeFacts {attached,finalized_here,late,unpayable:false,pause_refused:false})}
    fn fu(attached:bool,finalized_here:bool)->Option<StakeFacts> {Some(StakeFacts {attached,finalized_here,late:false,unpayable:true,pause_refused:false})}
    fn fp(attached:bool,finalized_here:bool)->Option<StakeFacts> {Some(StakeFacts {attached,finalized_here,late:false,unpayable:false,pause_refused:true})}
    fn t(status:u8,mine:bool)->Option<Tomb> {Some(Tomb {status,mine})}
    #[test] fn stake_fate_pins() {
        // (row, op, session, tombstone, stake to payer)
        let rows:[(u8,u8,Option<StakeFacts>,Option<Tomb>,bool);19]=[
            (1,42,f(true,true,false),t(2,true),true),
            (2,42,f(true,false,false),t(2,false),true),
            (2,42,f(true,true,false),t(2,false),true),
            (3,42,f(true,false,true),t(2,false),false),
            (3,42,f(true,false,true),t(2,true),false),
            (4,42,f(true,false,false),t(2,true),false),
            (5,42,F,t(2,true),true),
            (7,45,F,None,true),
            (8,45,f(false,false,false),t(2,false),false),
            (9,45,f(false,false,false),None,false),
            (9,45,f(false,false,false),t(1,false),false),
            (10,45,f(true,false,false),t(1,false),true),
            (10,45,f(true,false,false),t(2,false),true),
            (11,45,f(true,false,true),t(2,false),false),
            (11,45,f(true,false,true),t(1,false),false),
            (12,45,f(true,true,false),t(2,true),true),
            (13,45,f(true,false,false),None,false),
            (13,45,f(true,false,false),t(1,true),false),
            (14,45,f(true,false,false),t(2,true),false),
        ];
        for (row,op,s,tb,want) in rows {assert_eq!(stake_fate(op,s,tb),want,"DESIGN 5.0a row {row}");}
        // An unknown status never counts as a lost race.
        assert!(!stake_fate(45,f(true,false,false),t(0,false)));
        assert!(!stake_fate(45,f(true,false,false),t(3,false)));
        // r3 D1 (row 15): op 45 returns the stake of a finalized, unpaid session whose recipient this program owns,
        // with no tombstone or with its own reservation. Not finalized (the payer did not finish in time): forfeit.
        assert!(stake_fate(45,fu(true,true),None),"r3 D1 unpayable finalized");
        assert!(stake_fate(45,fu(true,true),t(1,true)),"r3 D1 unpayable finalized, own reserve");
        assert!(!stake_fate(45,fu(true,false),None),"r3 D1 unpayable but not finalized");
        // V7 B2: a top-up payout refused by the pause returns the stake (finalized only; the bit is set after op 40).
        assert!(stake_fate(45,fp(true,true),None),"v7 pause-refused finalized");
        assert!(stake_fate(45,fp(true,true),t(1,true)),"v7 pause-refused finalized, own reserve");
        assert!(!stake_fate(45,fp(true,false),None),"v7 pause-refused but not finalized");
        assert!(!stake_fate(45,f(true,true,false),None),"r3 D1 finalized, payable, unpaid");
        // Op 42 never reads it: close runs only on a paid tombstone.
        assert_eq!(stake_fate(42,fu(true,false),t(2,true)),stake_fate(42,f(true,false,false),t(2,true)));
    }
    struct Rng(u64);
    impl Rng {fn next(&mut self)->u64 {self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0}
        fn pick(&mut self)->u64 {const E:[u64;8]=[0,1,2,890_880,1_000_000,u64::MAX/2,u64::MAX-1,u64::MAX];
            match self.next()%3 {0=>E[(self.next()%8) as usize],1=>self.next()%3_000_000,_=>self.next()}}}
    const MAX:i128=u64::MAX as i128;
    fn ok<T:PartialEq+core::fmt::Debug>(got:Result<T,ProgramError>,want:Option<T>,what:&str,i:usize) {
        match want {Some(w)=>assert_eq!(got.ok(),Some(w),"{what} {i}"),None=>assert!(got.is_err(),"{what} {i}: {:?}",got.ok())}
    }
    fn fit(v:i128)->Option<u64> {if (0..=MAX).contains(&v) {Some(v as u64)} else {None}}
    #[test] fn float_transition_pins() {
        let mut r=Rng(0x9e3779b97f4a7c15);
        for i in 0..20_000 {
            let (l,fl,res,out,a,b)=(r.pick(),r.pick(),r.pick(),r.pick(),r.pick(),r.pick());
            let (li,fi,ri,oi,ai,bi)=(l as i128,fl as i128,res as i128,out as i128,a as i128,b as i128);
            // admit: free = l - floor - reserved, floored at 0 step by step; needs short + rest
            let free=(li-fi).max(0);let free=(free-ri).max(0);
            let want=if ai+bi>MAX || free<ai+bi {None} else {fit(ri+bi).zip(fit(oi+ai))};
            ok(admit_t(l,fl,res,out,a,b),want,"admit",i);
            // draw: promise a, short b
            let want=if ai<bi || ri<bi || li<(fi+ri).min(MAX) {None} else {fit(oi+bi).map(|o|((ri-bi) as u64,o,(ai-bi) as u64))};
            ok(draw_t(l,fl,res,out,a,b),want,"draw",i);
            ok(release_t(res,a),fit(ri-ai),"release",i);
            ok(return_t(out,a),fit(oi-ai),"return",i);
            for kind in [62u8,61] {
                let want=if kind==62 {if res!=0 || out!=0 {None} else {fit(li-fi)}}
                    else {let spare=(li-(fi+ri).min(MAX)).max(0);let take=ai.min(spare);if take>0 {Some(take as u64)} else {None}};
                ok(gov_float_amount(kind,l,fl,res,out,a),want,if kind==62 {"gov 62"} else {"gov 61"},i);
            }
        }
        // Named edges.
        assert_eq!(admit_t(10,2,3,0,5,0).unwrap(),(3,5));
        assert!(admit_t(10,2,3,0,5,1).is_err());
        assert_eq!(draw_t(10,2,8,0,8,8).unwrap(),(0,8,0));
        assert!(draw_t(9,2,8,0,8,8).is_err());
        assert!(gov_float_amount(62,10,2,0,1,0).is_err());
        assert_eq!(gov_float_amount(61,10,2,3,0,100).unwrap(),5);
    }
}
#[cfg(test)]
mod v7_pause_tests {
    //! V7 B2 (DESIGN-V7 3.2, owner 12-10 scope): the paused byte's place and reading. The ops (57 pause, 58 unpause) and
    //! the refusals at op 53 and op 43 are exercised on the ELF by the harness lifecycle rows.
    use super::*;
    #[test] fn layout_pins() {
        assert_eq!((PAUSED_OFF,G_PAUSED,G_PAUSE_REFUSED,PAUSE_REFUSED_BIT),(180,96,97,4));
        assert_eq!(PAUSE_REFUSED_BIT&(LATE_BIT|UNPAYABLE_BIT),0);
    }
    #[test] fn paused_reads_nonzero() {
        let mut c=[0u8;CONFIG_BYTES];
        assert!(!paused(&c));
        for b in [1u8,2,255] {c[PAUSED_OFF]=b;assert!(paused(&c),"{b}");}
        // Only the paused byte counts.
        let mut d=[0xFFu8;CONFIG_BYTES];d[PAUSED_OFF]=0;assert!(!paused(&d));
    }
}
#[cfg(test)]
mod v7_fee_tests {
    //! V7 7.7 (owner 12-11, fees to the rent wallet): the fee wallet's place and the pure routing rule. Ops 41, 55 and
    //! 66 are exercised on the ELF by the harness lifecycle rows.
    use super::*;
    #[test] fn layout_pins() {
        assert_eq!((FEE_DEST_OFF,G_FEE_DEST),(181,98));
        assert!(FEE_DEST_OFF+32<=CONFIG_BYTES && FEE_DEST_OFF>PAUSED_OFF);
    }
    #[test] fn route_legacy_takes_no_wallet() {
        let z=[0u8;32];
        assert_eq!(fee_route(&z,None,||panic!("no rent read")).unwrap(),FeeRoute::Float);
        let w=[7u8;32];
        for writable in [true,false] {
            assert_eq!(fee_route(&z,Some((&w,writable)),||Ok(false)),Err(ProgramError::Custom(100+G_FEE_DEST)));
            // The System program's address is zero: it never passes as the fee wallet of an unset Config.
            assert_eq!(fee_route(&z,Some((&z,writable)),||Ok(false)),Err(ProgramError::Custom(100+G_FEE_DEST)));
        }
    }
    #[test] fn route_set_needs_exactly_that_wallet() {
        let d=[7u8;32];let other=[8u8;32];
        assert_eq!(fee_route(&d,Some((&d,true)),||Ok(false)).unwrap(),FeeRoute::Wallet);
        assert_eq!(fee_route(&d,Some((&other,true)),||Ok(false)),Err(ProgramError::Custom(100+G_FEE_DEST)));
        assert_eq!(fee_route(&d,None,||Ok(false)),Err(ProgramError::Custom(100+G_FEE_DEST)));
        assert_eq!(fee_route(&d,Some((&d,false)),||Ok(false)),Err(ProgramError::Custom(100+G_FEE_DEST)));
        // Each byte of the address counts.
        for i in 0..32 {let mut x=d;x[i]^=1;assert_eq!(fee_route(&d,Some((&x,true)),||Ok(false)),Err(ProgramError::Custom(100+G_FEE_DEST)));}
        // Nobody stuck: a wallet that would stay under rent sends the fee to the Float, never blocks the payout.
        assert_eq!(fee_route(&d,Some((&d,true)),||Ok(true)).unwrap(),FeeRoute::Float);
        // The wrong wallet is refused before any rent read.
        assert_eq!(fee_route(&d,Some((&other,true)),||panic!("no rent read")),Err(ProgramError::Custom(100+G_FEE_DEST)));
    }
    #[test] fn zero32_pins() {
        assert!(zero32(&[0;32]));
        for i in 0..32 {let mut x=[0u8;32];x[i]=1;assert!(!zero32(&x),"{i}");}
    }
    /// r28 L1: op 66's wallet policy. Each condition alone refuses; the curve check is not asked when an earlier one fails.
    #[test] fn op66_wallet_policy() {
        let d=[7u8;32];
        assert!(fee_wallet_ok(&d,&d,true,0,||true));
        assert!(!fee_wallet_ok(&d,&d,true,0,||false),"off-curve (a PDA)");
        assert!(!fee_wallet_ok(&d,&d,false,0,||panic!("no curve read")),"not System-owned");
        assert!(!fee_wallet_ok(&d,&d,true,1,||panic!("no curve read")),"holds data");
        for i in 0..32 {let mut x=d;x[i]^=1;assert!(!fee_wallet_ok(&d,&x,true,0,||panic!("no curve read")),"other account {i}");}
    }
}
#[cfg(test)]
mod v7_rollover_tests {
    //! V7 rollover (tree-rollover.md 12, unit part): header places, the 60% rule, the op 56 predicate, the seal
    //! arithmetic and the cumulative note count. Ops 41, 55, 56 and 65 run on the ELF in the harness rollover rows.
    use super::*;
    #[test] fn layout_pins() {
        assert_eq!((NT_ID_OFF,NT_STATE_OFF,NT_BUMP_OFF,NT_STANDBY_OFF,NT_SEALED_SLOT_OFF,NT_CAP_OFF,POOL_ACTIVE_OFF),(20,25,26,27,28,36,100));
        assert_eq!((G_NEXT_TREE_MISSING,G_NOT_ACTIVE_TREE,G_OPEN_TREE,G_BAD_NEW_TREE),(94,99,100,101));
        // Zero reads as legacy: full capacity.
        let nt=alloc::vec![0u8;NOTETREE_BYTES];
        assert_eq!(tree_cap(&nt),pool_stmt::notetree::TREE_CAPACITY);
    }
    #[test] fn may_open_table() {
        for cap in 1u32..=40 { for next in 0..=cap { for sb in 0..=2u8 {
            let want=sb==0 && 5*next>=3*cap;
            assert_eq!(may_open(next,cap,sb),want,"{next}/{cap} sb {sb}");
        }}}
        let c=pool_stmt::notetree::TREE_CAPACITY;
        assert!(!may_open(629_145,c,0) && may_open(629_146,c,0) && !may_open(c,c,1));
        assert!(!may_open(9,16,0) && may_open(10,16,0));
    }
    #[test] fn refund_open_table() {
        for cap in 1u32..=40 { for next in 0..=cap { for sb in 0..=2u8 {
            assert_eq!(refund_open(next,cap,sb),sb==0 && next+1==cap,"{next}/{cap} sb {sb}");
        }}}
        assert!(!refund_open(u32::MAX,u32::MAX,0));
    }
    fn tree(next:u32,cap:u32,sb:u8,id:u32)->Vec<u8> {
        let mut nt=alloc::vec![0u8;NOTETREE_BYTES];
        wr_u32(&mut nt,4,next);wr_u32(&mut nt,12,1);wr_u32(&mut nt,NT_CAP_OFF,cap);nt[NT_STANDBY_OFF]=sb;wr_u32(&mut nt,NT_ID_OFF,id);
        nt
    }
    #[test] fn append_last_slot_needs_standby() {
        let cm=[0u8;36];
        let mut pd=alloc::vec![0u8;POOL_BYTES];
        let mut nt=tree(15,16,0,3);
        let (nt0,pd0)=(nt.clone(),pd.clone());
        assert_eq!(notetree_append(&mut nt,&mut pd,&cm),Err(ProgramError::Custom(100+G_NEXT_TREE_MISSING)));
        assert_eq!((nt,pd),(nt0,pd0),"refusal changes nothing");
    }
    #[test] fn append_counts_and_stays_active_below_last() {
        let cm=[0u8;36];
        let mut pd=alloc::vec![0u8;POOL_BYTES];
        wr_u64(&mut pd,84,1_000);wr_u32(&mut pd,POOL_ACTIVE_OFF,3);
        let mut nt=tree(14,16,0,3);
        notetree_append(&mut nt,&mut pd,&cm).unwrap();
        assert_eq!((rd_u32(&nt,4),rd_u64(&pd,84),rd_u32(&pd,POOL_ACTIVE_OFF),nt[NT_STATE_OFF]),(15,1_001,3,0));
        // A sealed tree takes nothing.
        let mut s=tree(3,16,1,3);s[NT_STATE_OFF]=NT_SEALED_FULL;
        assert_eq!(notetree_append(&mut s,&mut pd,&cm),Err(ProgramError::Custom(100+G_NOT_ACTIVE_TREE)));
        let mut f=tree(16,16,1,3);
        assert_eq!(notetree_append(&mut f,&mut pd,&cm),Err(ProgramError::Custom(100+G_TREE_FULL)));
    }
}
#[cfg(test)]
mod v7_pda_tests {
    //! V7 7.6: each cluster's compiled singleton table equals `find_program_address` for that cluster's program id,
    //! and the build's cluster feature picks its own table.
    use super::*;
    fn derived(t:&Singletons) {
        for (seed,want) in [(&b"pool-r4"[..],&t.pool),(b"notetree-r4",&t.notetree),(b"config-r4",&t.config),(b"float-r4",&t.float)] {
            assert_eq!(&Address::find_program_address(&[seed],&t.program),want,"{}",core::str::from_utf8(seed).unwrap());
        }
    }
    #[test] fn localnet_table() {derived(&LOCALNET_PDAS);assert_eq!(LOCALNET_PDAS.program.as_ref(),&pool_stmt::POOL_PROGRAM_ID);}
    #[test] fn devnet_table() {derived(&DEVNET_PDAS);}
    #[test] fn mainnet_table() {derived(&MAINNET_PDAS);}
    #[test] fn devnet_rehearsal_table() {derived(&REHEARSAL_DEVNET_PDAS);}
    #[test] fn build_picks_its_cluster() {
        let want=match pool_stmt::CLUSTER_NAME {"localnet"=>&LOCALNET_PDAS,"devnet" if cfg!(feature="rehearsal")=>&REHEARSAL_DEVNET_PDAS,"devnet"=>&DEVNET_PDAS,"mainnet-beta"=>&MAINNET_PDAS,c=>panic!("{c}")};
        assert!(PDAS.program==want.program && PDAS.pool==want.pool && PDAS.notetree==want.notetree && PDAS.config==want.config && PDAS.float==want.float);
        // The four program ids differ, so no table is reused for another cluster or for the rehearsal build.
        let ids=[LOCALNET_PDAS.program,DEVNET_PDAS.program,MAINNET_PDAS.program,REHEARSAL_DEVNET_PDAS.program];
        for i in 0..4 {for j in 0..i {assert!(ids[i]!=ids[j],"{i} {j}");}}
    }
}
