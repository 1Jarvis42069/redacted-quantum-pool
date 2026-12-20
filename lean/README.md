# lean-pool: formal model of the SOL privacy pool's state machine

This is a Lean 4 model of the pool program, now pinned at the V7 round-5 pool `66e7188` (op 67 destination must pass the vault's reserved-zero rule; the copied lines are byte-identical to the earlier pins `d860c6a`, `b5acf5d`, `73516d2` and `c9128a8`, only shifted) (first built at freeze-r2; see "V7 tree rollover and fee destination" below and `rust-snapshot/HISTORY`). It covers the balances, the float, the note tree, nullifiers, sessions, governance and the fee rule (contribution and relayer K). Op 67 (the governance handover, which also clears every pending schedule) is not modelled: every governance theorem holds for a fixed governance key, and nothing here may be cited as "governance never changes". The safety properties (a) to (g) are proved over every reachable state, along with theorems for the G1-G4, G6-G10, G12, G14, G16, G17, G18 and G19 fixes, the bound on G11/G13, the new G20 and G21, the refuse-at-birth alternative, and the move-slot rule. Nine pure Rust functions (`valid_suite`, `free_after_reserve`, the B-10 float cores `admit_t`, `draw_t`, `release_t`, `return_t`, `gov_float_amount`, and `lost_race`, `stake_fate`) are extracted with Aeneas and proved equal to the model. The F-1 stake finding is proved in `Economics.lean`.

- **Source (original pin; the current one is in `rust-snapshot/SOURCE_COMMIT`):** freeze-r2, `research/push-to-mainnet/freeze2/pool` at commit `5a3b3f4a8106b0e0e429eb14c3ed7495084e0dbf` (Freeze 2: P1a, P1b, P2 per-session deadline via op 63, P3a/P3b one fee on every note action and fee-only spends, P4, B-10 pure float/stake cores), copied into `rust-snapshot/` with `git archive`. The previous pin, reviewer-poolfix `9e5f26c`, is modelled at lean-pool `c12742e` (older pins: 64aefd4 at `422f259`, 8a99bc2 at `fa395f5`, 8a96b14 at `f9596fa`, be7608c at `f4eb6f1`, 4150eec at `b37f1bd`); see `rust-snapshot/HISTORY`.
- **Build:** `./run.sh`. It is local only. It checks:
  - the snapshot sha;
  - that the hand-written Lean has no `sorry`, `admit`, `axiom` or `unsafe`;
  - the model build, with its axioms compared against `axioms.txt`;
  - the Rust → Charon → Aeneas regeneration, compared against the checked-in output;
  - the helper proofs, with their axioms compared against `extract/axioms.txt`.
- **Result:** zero `sorry`. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`, or a subset (`axioms.txt`).

## Layout

| File | Contents |
|---|---|
| `lean/LeanPool/Basic.lean` | Accounts, transfers, `applyAll`; conservation lemmas |
| `lean/LeanPool/Model.lean` | `State`, `Params`, the `Step` relation (one constructor per Rust path), `Init`, `Reach`, `rustParams` (Rust constants) |
| `lean/LeanPool/Invariants.lean` | `Inv` (23 fields, including `PaidOK`: the ghost `paid` flag ⇔ finalized and the tombstone names the session, and `LateOK`: a late session has a tombstone and never finalized, and an attached session has no program-owned phase-1 role) and `reach_inv`: it holds in every reachable state |
| `lean/LeanPool/Theorems.lean` | Properties (a) to (g), the fee rule, one theorem per G fix (G14 and G16 included), the move slot |
| `lean/LeanPool/Findings.lean` | The G11/G13 overpay bound, the by-design cap clip, G18 context, the new G20 and G21, the refuse-at-birth alternative (`AltStep`, `AltReach`), and non-vacuity checks |
| `lean/LeanPool/Pause.lean` | V7 B2 entry-only pause (pool 1a6b3a6): ops 57/58 change only the byte (`v7_pause_inert`, `v7_paused_only_by_setPause`), no value enters while paused (`v7_paused_no_entry`), the pause record is inert (`v7_pause_record_inert`), the `PauseOK` invariant (`pause_ok`), the bit's only writer (`v7_bit_only_paused_payout`), no payout after it (`v7_refused_no_payout`) |
| `lean/LeanPool/Economics.lean` | The relayer's stake: exactly when it is forfeited (`fateBack`, `e_stake_fate`, `e_forfeit_iff`, `e_unfinished_forfeits`), and the F-1 fix of r3 D1 (`e_recorded_back`, `e_recorded_removed_back`, `e_record_fires`, `e_recorded_step`, `e_recorded_forever`, `e_toggle_closed`, `e_unrecorded_forfeits`, `e_owned_finalize_fires`; `e_f1_counterexample` of 1156c96 no longer holds and is removed) |
| `lean/LeanPool/Rollover.lean` | V7 tree rollover and fee destination (pool c9128a8): the tree-order invariant `TreeOrd` (`reach_treeOrd`), T-RING, T-CAP, T-ORDER, T-FROZEN, T-FEE, tombstones across trees, the op 56 predicate and op 65 liveness (list in the last section below) |
| `REFINEMENT.md` | Every model precondition mapped to the Rust file:line guard and error code; the audit findings |
| `extract/` | `make-crate.sh` copies the nine original functions and the six r29 F-4 helpers byte for byte from the snapshot. Aeneas output (`-split-files`) is in `extract/lean/PoolPure/`, with the hand-written `FunsExternal.lean` for `from_ne_bytes` and `Option::eq`; proofs are in `extract/lean/PoolPureProofs.lean` |

## Modelling choices

- **Relational semantics.** `Step P s op s'` is one successful instruction. Failed instructions and idempotent retries are `idle`, meaning nothing changes.
- **Balances.** Every balance change is a list of transfers, so conservation is proved once for all operations. Balances are `Int` and rent amounts are free numbers. The model allows at least everything the Rust allows, which is the safe direction for safety properties.
- **Opaque parameters.** Hashes (`commit`, `rootOf`), the STARK verifier (`verify`) and the rent and fee constants are parameters, not axioms. The theorems hold for every choice of them.
- **Environment steps.** The model includes the clock (`tick`) and `donate`, which lets anyone credit any account. Lamport transfers into PDAs are real on Solana. Allowing them is what exposed G3 at 4150eec and G8 at be7608c; `g8_release_all` is proved with them.
- **Ghost state.** `paidLog`, `depLog`, the in/out/gift counters, each session's ring and tree at birth, and `Session.paid` (this record paid its nullifier) carry the history the properties talk about. `Session.late` is not ghost: it is the Rust late-attach byte.
- **Resends.** The op 39 resend is `idle` plus a `noteTx`; its guard is the predicate `resendOk` (G16), with the pre-fix `resendOkOld` kept for comparison.

## Theorems (all in namespace `LeanPool`)

| Property | Theorem | Statement (informal) |
|---|---|---|
| invariant | `reach_inv`, `reach_star` | `Inv` holds in every reachable state (needs `0 < ringLen`), and reachability is closed under any number of steps |
| (a) | `a_paid_nodup` | consumed nullifiers are pairwise distinct along any execution |
| (a) | `a_log_only_payout` | the paid log grows only at a payout, by one nullifier that had no tombstone |
| (a) | `a_pool_debit` | every pool debit is a fresh-nullifier payout, an exact pending refund, or the op-62 sweep that leaves rent + tracked |
| (b) | `b_conservation` | every step only moves lamports: the total over any duplicate-free list covering the transfers is unchanged (K and contribution included) |
| (b) | `b_pool_ledger` | pool = rent + tracked + untracked surplus |
| (b) | `b_flow_ops` | the counters move only on deposit/exit; the surplus changes only on a donation or op 62 |
| (c) | `c_payout_pinned`, `c_ring_is_history` | a payout's root is the session's pinned root, it was in the ring at birth, and the ring is the last `ringLen` roots |
| (d) | `d_float_covers_reserve`, `d_gov_keeps_reserve`, `d_migrate_only_idle` | float ≥ floor + reserved; governance never touches the reservation; op 62 only with no session |
| (e) | `e_float_debit`, `e_contrib_debit` | every float debit is session fronting or a timelocked governance move (51 keeps the contributions); the contribution counter falls only through 61 or 62 |
| (f) | `f_deposit_bind`, `f_deposit_once`, `f_append_bound`, `f_leaf_sources` | a deposit takes exactly `amount` for `commit(pre, amount)` and pays once; op 55 appends only a stored leaf; every leaf is a deposit or a verified change note |
| (g) exit | `g_exit_split` | recipient + K + contribution = amount; the relayer's exit net is exactly `5000·min(txc + CLOSE_SIGS, cap) ≥ 0` |
| (g) exit | `g_exit_cost_ok` | the birth check (`G_EXIT_COST`) implies the payout check, so op 41 cannot then fail on cost |
| (g) | `g_contrib_bounded` | the live, pending and every snapshot contribution are ≤ 1,000,000 (the default is 0.0001 SOL = 100,000) |
| (g) deposit | `g_dep_append_split`, `g_dep_cancel_split`, `kDep_le_ceiling` | relayed op 55 and op 56 split the escrow exactly: K ≤ budget, the depositor gets the rest of the budget, the relayer's net ≥ 0, the contribution goes to the float only on append |
| G1 | `g1_reclaim_guard` | every op 45 uses the declared hash; a non-payer reclaim before the deadline needs an attached session that lost the race |
| G2 | `g2_close_bound` | close needs an attached session and its own bound tombstone |
| G3 | `g3_counters`, `g3_donate_inert`, `g3_reclaim_fires` | each session's recorded fronted amounts are ≤ `outstanding` and its promise ≤ `reserved` (the invariant has the exact sums), so the `checked_sub`s never fail; a donation moves no counter; after the deadline reclaim always fires, with no balance side condition |
| G4 | `g4_withdraw_timelocked` | op 51 pays only after schedule + 48 h and keeps floor + reserved + contributions |
| G6 | `g6_payout_no_pda` | a payout credits no session PDA and no pending account |
| G7 | `g7_surplus_swept` | op 62 leaves the pool at exactly rent + tracked |
| move slot | `move_schedule_needs_free`, `move_never_overwritten` | a schedule needs an empty slot; a scheduled move is only kept, cancelled by its own kind, or activated, never replaced. **Holds for the model only (audit V7R4-A-1):** the Rust reading of `move_never_overwritten` no longer holds at the current pin, because op 67 (the handover, not modelled) also empties a populated move slot (pool `lifecycle.rs` op 67 clears it; the gate's `gov67-clears-move` mutation pins that). To model it: add op 67 to the theorem's disjunction, keeping the 48 h condition on activation only |
| G8 fix | `g8_close_fires`, `g8_donation_left_in_place`, `g8_release_list`, `g8_release_all`, `g8_no_lock` | close needs no balance condition; a donation to a System-owned role stays put; from every reachable state some continuation removes every session and returns `reserved = outstanding = 0` (so no donation can lock a session, and op 62 stays reachable) |
| G9 fix | `g9_reclaim_stake_back`, `g9_close_stake_back`, `g9_unpaid_forfeits`, `g9_reused_digest_reclaim`, `g9_reused_digest_close`, `g9_paid_gets_stake`, `g9_tombstone_kept` | the stake goes back only on a lost race or to the record that paid; an unpaid, unlost record forfeits (the reused-digest path now leaves the payer's wallet unchanged); the payer of record always gets it; a tombstone is never removed or debited |
| G10 fix | `kDep_exact`, `g10_each_unit_paid`, `g10_append_k_exact`, `g10_cancel_k_exact` | every counted deposit unit is paid: `K = seen_rent + 5000·u` with `u ≤ 4` on op 55 and op 56 |
| G12 fix | `g12_exit_sig_bounds`, `g12_relayer_net` | withdrawal K covers the relayer's own close, is ≤ 5000·(txc + CLOSE_SIGS) and exact below the cap; payout then close gives the payer exactly `exitSig + stake` |
| G11/G13 | `g11_g13_overpay_bound`, `g11_g13_rust_cap` | the depositor pays the relayer at most `seen_rent + 5000·4` (20,000 lamports over the rent) per deposit |
| by design | `design_exit_k_clipped` | withdrawal K stops growing once `txc + CLOSE_SIGS ≥ cap` |
| G14 fix | `g14_late_forfeits`, `g14_late_removal`, `g14_born_late_no_stake`, `g14_attach_first_keeps_stake` | a session born while its declared nullifier already has a tombstone is late; a late session never gets its stake back on any later path (op 45 with any hash and op 42 forfeit, and the step that removes it leaves the payer's wallet unchanged) |
| G16 fix | `g16_resend_ok`, `g16_resend_after_donation`, `g16_program_owned_refused`, `g16_program_owned_unreachable` | every reachable attached session passes the resend check whatever was donated (the old check refused after a donation); a program-owned phase-1 role is refused, and that state is unreachable once attached |
| G17 fix | `g17_birth_sets_late`, `g17_declared_fixed`, `g17_attach_declared`, `g17_attach_refuses_other_nf`, `g17_bound_is_declared`, `g17_owner_reclaim`, `g17_owner_close`, `g17_attach_ignores_tombstones`, `g17_owner_attach_then_reclaim`, `g17_removal_returns_stake`, `g17_paid_during_setup` | `late` and the declared nullifier are fixed at birth; a proof with a different nullifier never attaches; a session born before the payout is never late; once another session pays, an attached one gets its stake back from anyone's op 45 and its op 42, and an unattached one attaches (the payout cannot block it) and then gets it back the same way; every removal returns it except an op 45 on a never-attached session |
| G18 fix | `g18_unattached_forfeits`, `g18_unattached_removal`, `g18_never_attached_no_stake` | an unattached session never gets its stake back: op 45 forfeits it for every hash, and the step that removes it is its payer's op 45 or comes after the deadline, leaving the payer's wallet unchanged |
| G19 fix | `g19_outcome_fixed`, `g19_no_wrong_hash_forfeit` | two op 45s that remove the same session from the same state end in the same state, so the caller's hash decides nothing; if the declared hash returns the stake, every op 45 does |
| G20, G21 | `g20_attached_hold_free`, `g21_unattached_hold`, `g21_rust_timeout` | attached copies of one note are released with their stakes back once one pays; an unattached session holds its promise until the deadline (9,000 slots) and forfeits one stake |
| alternative | `alt_reach`, `alt_never_late`, `alt_g17_owner_attach_then_reclaim`, `alt_fresh_birth` (+ `born_sets_late`, `alt_of_no_birth`, `no_birth_of_removal`) | refuse-at-birth reaches a subset of states, has no late session, keeps the G17 owner path, and still allows every fresh birth (so G20 and G21 remain) |
| helpers | `sess_step`, `sess_persist` | a live session keeps its declared nullifier, late flag and (once attached) statement until op 42 or op 45 removes it |
| helper | `pool_pure.free_after_reserve_spec`, `pool_pure.valid_suite_spec` | the **extracted Rust** helpers equal the model guards for all u64 inputs |
| sanity | `init0_ok`, `deposit_fires`, `relay_deposit_fires` | the initial state exists; with the Rust constants a self deposit and a relayed deposit fire |

## Audit findings (file:line, traces and fixes in REFINEMENT.md)

G1-G4, G6 and G7 (4150eec), G8, G9, G10 and G12 (be7608c), G14 and G16 (8a96b14), G17 (7192aa4) and G18 and G19 (e78165b) are fixed at 9e5f26c; their theorems are listed above. G11 and G13 are open by design (the program cannot see the fee payer) and are bounded by `g11_g13_overpay_bound`. G15 (Info, at most 5,000 lamports) is unchanged.

New at 9e5f26c (severities are my rating; figures from the BRIEF9 harness runs):
- **G20 (Medium-Low):** any number of payer keys can attach copies of one note's input and proof; while they wait each holds about 0.87 SOL of float, and once the griefer pays the note with one of them every copy gets its stake back. Holding about 9 sessions (an 8 SOL float) costs at most about 0.0165 SOL per hour in setup fees plus one proof and deposit cycle (`1681`, `1871-1879`, `1895`; `g20_attached_hold_free`). Options for owner in REFINEMENT.md.
- **G21 (Low):** an unattached session (any declared hash, including the born-late copier) holds its float until the deadline and forfeits one stake (34,326,720 lamports) per hold of up to 9,000 slots: about 0.31 SOL per hour to fill an 8 SOL float. This is the price the G18 fix sets (`1880-1884`, `1892-1897`; `g21_unattached_hold`).
- **Refuse-at-birth alternative:** modelled and proved not to break G9, G14 or G17 (`alt_reach`, `alt_never_late`, `alt_g17_owner_attach_then_reclaim`). It does not close G20 or G21 (`alt_fresh_birth`), so it changes no griefing cost. It only makes the late flag dead code.

## What is NOT covered

1. **Privacy (zero knowledge).** Nothing here says what an observer learns. Unlinkability, anonymity sets and timing are out of scope.
2. **STARK soundness.** `verify` is opaque. Every property about payouts is conditional on the verifier accepting only true statements. The Rust verifier (queries, setup, cache) is not modelled.
3. **The hash functions.** `commit` and `rootOf` are arbitrary functions. Collision resistance is not used and not proved. The Poseidon or keccak code in `pool_stmt` is not looked at.
4. **The gap between Rust and the model.** Apart from the two extracted helpers, the link from each Rust instruction to its `Step` constructor is the **hand-checked** table in REFINEMENT.md. A missed guard or a misread line would not be caught by Lean. Byte layouts (offsets in `cfg` and in session meta), PDA derivation, account-owner and signer checks, u64 overflow, and the order of checks inside an instruction are all outside the model.
5. **The Solana runtime.** Not covered: CPI semantics, rent-exemption rules, account reallocation, the `System` program, the clock sysvar, transaction atomicity across the multi-call session setup, and compute units and transaction size (whether an honest flow actually fits).
6. **Liveness.** The properties are safety properties, except `g3_reclaim_fires`, `g8_close_fires` and `g8_release_all`: from any reachable state, the clock passing the deadlines plus reclaims by anyone empty every session. The model has no transaction fees or compute limits, so this says the program allows it, not that someone pays for it.
7. **Commits after 9e5f26c.** Also not covered: who pays a transaction fee (G11/G13) and the exact unique-signer count of a transaction. The model takes signer units as free input, bounded by the Rust caps (`G_DEPOSIT_SIGS`, the 2-signer account lists of op 53 and op 56, the suite cap).
8. **Ops 46, 49, 50, 52, and 20-22/30-36** (upload, config writes, queries, setup). They are folded into the opaque verifier or treated as config.

## Left for later work

- **Make the refinement machine-checked.** Extract each instruction with Charon and Aeneas and prove it refines its `Step` constructor. The blocker is `pinocchio` account views and `unsafe` owner reads, which need a hand-written Lean model of the account API.
- **Conditional theorems that use collision resistance** of `commit`.

## Reproducing

`./run.sh` assumes `../lean-wots/run.sh` has run once on this machine. That run installs elan, Lean v4.36.0, the Rust nightly, Aeneas nightly-2026.11.23-2e3d448 and the Mathlib build that `extract/lean/.lake/packages` links to. The core model (`lean/`) needs only the Lean toolchain. It uses no Mathlib.

## r3-fix-stake (2026-11-30)

Branch `r3-fix-stake`: the model follows pool commit `990df24b25e86a942e236e11c9d20ad73b44611b` (second commit; the first was `e58efbe`, whose owner-read-at-op-45 rule is replaced, see "D1 toggle" below) (branch `r3-fix-stake` of `research/push-to-mainnet/freeze2/pool`, on freeze-r3 `32d22dd`; `lifecycle.rs` is byte-identical between freeze-r2 `5a3b3f4` and freeze-r3). Everything above that says freeze-r2 `5a3b3f4` describes the base; the differences are:

- **D1.** `Step.finalize` lost its owned-recipient hypothesis (op 40 no longer runs `G_OWNED_RECIPIENT`). `ownedBack`: the session finalized and its declared recipient is owned by the pool program and is not the float. `Step.reclaim` sends the stake by `reclaimBack = stakeBack || ownedBack`. New theorems: `e_owned_finalized_back`, `e_owned_removed_back` (any removal of such a session pays the whole stake to the payer), `e_owned_finalize_fires` (the payer can still finalize after the assign), `e_owned_forever`, `e_f1_closed` (the old counterexample's execution now ends with the stake back), `e_unfinished_forfeits` (what still forfeits). `e_f1_counterexample` is gone: its conclusion is false for a finalized session.
- **D1 toggle (990df24), replaces the D1 rule above.** New session field `unpayable` (bit 1 of the tail byte at `LATE_ATTACH_OFF`). New step `Step.payoutRecord`: op 41 on a finalized, non-fee-only session inside its deadline whose recipient the program owns succeeds, pays nothing and sets the bit. `ownedBack` is now `finalized && unpayable`: op 45 reads the record and not the recipient's owner. New step `Step.unassign` (an address goes back to System), so the toggle is in the model. Theorems: `e_recorded_back`, `e_recorded_removed_back` (any removal of a recorded session pays the whole stake to the payer), `e_record_fires` (the relayer's own op 41 makes the record; nobody else can stop it), `e_recorded_step` and `e_recorded_forever` (no step clears the record), `e_toggle_closed` (assign, record, unassign, deadline, reclaim: stake back), `e_unrecorded_forfeits` (without the record an unpaid session forfeits whoever owns the recipient, so the reverse toggle gains nothing). Removed: `e_owned_mono`, `e_owned_step`, `e_owned_forever`, `e_owned_finalized_back`, `e_owned_removed_back`, `e_f1_closed` (they were about the owner read).
- **A2 (990df24).** `Params.rent0`; `birthOk` for a relayed exit is `kMax + rent0 + charged ≤ amount` (`G_EXIT_RENT`, Custom 195). `a2_relayed_recipient_rent`: an admitted relayed exit pays its recipient at least `rent0` at op 41.
- **D3.** `Step.openSession` has the hypothesis `s.nullifiers dNf = none` (`G_BORN_PAID`). `d3_birth_not_late`: every session is born not late. `g18_birth_any_nullifier` now needs the other hash to be unpaid.
- **Extraction.** `StakeFacts` has the field `unpayable`; `stake_fate_reclaim` proves `stake_fate(45, ..)` equal to `reclaimBack`.
- **Not modelled.** The runtime's rent check itself (the model proves the amount, `a2_relayed_recipient_rent`, not that the runtime then accepts the credit); a recipient that holds data. `payoutRecord` leaves out the other op 41 checks the Rust runs first (amount cap, `require_payable`, check 21), which only makes the model allow more. Line numbers quoted in REFINEMENT.md are those of `e58efbe`; 990df24 shifts them by up to 12 lines, and only the extraction ranges were re-pinned.

## V7 B2 entry-only pause (2026-12-10)

Branch `v7`: the model follows pool commit `1a6b3a6ad9e76a816251d1e717ae1a497848f6ae` (branch `v7-pool-pause` of `research/push-to-mainnet/freeze2/pool`; design in `push-to-mainnet/audit-loop/v7/b2-pool-pause.md`). Only `lib.rs` (route `45..=58`) and `lifecycle.rs` differ from 990df24; Cargo files are identical. Differences in the model:

- **State and session.** `State.paused` (Config [180], nonzero = paused; `Init` has it false). `Session.pauseRefused` (bit 2 of the tail byte at `LATE_ATTACH_OFF`, `PAUSE_REFUSED_BIT`).
- **Ops 57/58.** New step `Step.setPaused` (label `Op.setPause`, `isGov`): governance writes the byte and nothing else.
- **Entry doors.** `depositSelf`/`depositRelay` need `paused = false` (op 53 `check_entry_open`, after the idempotent returns, so `depositLegacy` is unchanged). `openSession` needs `dTop = true → paused = false` (op 43 top-up birth). `payoutTopup` needs `paused = false`.
- **Op 41.** Every payout step (`payoutExit`, `payoutTopup`, `payoutRecord`) needs `pauseRefused = false` (`G_PAUSE_REFUSED`, Custom 197). `payoutRecord` also needs `topup → paused = false` (the pause branch comes first). New step `payoutPauseRecord`: a finalized attached top-up inside its deadline, pool paused, tombstone not naming this session (V7-B2-L1; that case is the idempotent Ok = `idle`) → sets the bit, nothing else.
- **Op 45.** `reclaimBack = stakeBack || ownedBack || pauseBack`, `pauseBack = finalized && pauseRefused` (`stake_fate`). `fateBack` gains the same disjunct.
- **Extraction.** `StakeFacts.pause_refused`; `stake_fate_reclaim` proves `stake_fate(45, ..)` on both recorded bits equal to the new `reclaimBack`; `stake_fate_close` holds for every value of both bits.
- **Restated theorems** (the property changed, so the statement does): `e_forfeit_iff`, `e_f1_unpaid_attached`, `e_unrecorded_forfeits`, `g9_reused_digest_reclaim` (a pause-recorded session is excluded from forfeit), `e_record_fires`, `e_toggle_closed` (need the bit clear and, for a top-up, the pool unpaused). `e_honest_payout_fires` keeps its statement (an exit never carries the bit, `pause_ok`).
- **New theorems.** `lean/LeanPool/Pause.lean` and the last section of `Economics.lean`; listed in `push-to-mainnet/audit-loop/v7/lean-v7.md`.

## V7 tree rollover and fee destination (2026-12-11)

Branch `v7-rollover`: the model follows the unified pool commit `c9128a883fbf44d45055433a2fa9f8994347812e` (`/tmp/v7-unified/pool`; program content = pool `0c16319`; `rust-snapshot/`, lifecycle.rs sha256 `6ba3cccc…18076`). The pool commits modelled are `c0551f4` (rollover, ops 65/56, multi-tree `check_tree`), `5e178b9` (fee destination, op 66, fee wallet on ops 41/55) and `a181cd7` (r28 L1: op 66 accepts only a System-owned, data-less, on-curve wallet; L2: op 55 falls back to the Float when the wallet would stay under rent) and `600b2df` (r29 reviewer L-3: ops 41 and 55 re-check the wallet at every credit, `wallet_cannot_take`: not System-owned, holding data, or under rent → the Float; never a refusal; plus the devnet-only `rehearsal` capacity). Design: `push-to-mainnet/audit-loop/v7/research/tree-rollover.md` section 11. Extraction ranges re-pinned (content unchanged, see `extract/make-crate.sh`).

- **State.** `State.trees : Nat → Option Tree` (leaves, root ring, `sealed`, `standby`, `cap`), `State.active` (Pool [100]), `State.feeDest : Option Addr` (Config `FEE_DEST_OFF`, zero = `none` = the Float). The single global ring is gone; `State.leaves` stays as every append over all trees (`note_count`, `last_commitment`). `Session.tree` is a ghost: the tree whose ring held the root at birth. New account `Acct.tree k`.
- **Ops 55 and 41.** Append into the active tree only, guarded by `canPush` (not sealed, below cap, last slot only with a standby; `notetree_append` lifecycle.rs:548-559); `Tree.push` seals at capacity and `nextActive` moves `active` by one (586-591). Both ops send the fee to `feeSink P s b fee` (`hdet`), a function of state: the Float with no wallet set, else the wallet when it is still `plain` (System-owned, data-less; `State.plain`, flipped by its key holder, `Step.replumb`) and ends at or above `rent0`, else the Float; `feeOk41` (the configured sink or the Float) follows (`feeSink_ok`); `contrib` grows by `feeC sink fee` (only Float credits count).
- **Op 65 `Step.openTree`, op 66 `Step.setFeeDest` (needs `P.onCurve` and `plain`), op 56 `refundOpen`, op 43 the note's own tree's ring (op 40 any valid tree).** `Params.onCurve`/`pdaAddr`/`pdaNotKey`/`floatPda` state the static half of the op 66 wallet policy and that no model PDA's address is on the curve (a parameter field, not an axiom; `rustParams` gives a witness).
- **Restated theorems.** `g_dep_append_split` returns the op 55 sink (`∃ sink, feeOk41 s sink ∧ …`); `g_exit_split`, `g10_append_k_exact`, `g12_relayer_net` and `g11_g13_overpay_bound` carry the fee sink; each per-party balance equation assumes `feeDest ≠ some <that party>` (otherwise that party also gets the fee). `e_honest_payout_fires` takes an active tree with `canPush`. `c_ring_is_history` and `c_payout_pinned` are per tree.
- **New theorems** (`Rollover.lean`, all in `axioms.txt`):
  - T-RING `t_sealed_step`, `t_ring_sealed`: a sealed tree, ring included, never changes.
  - T-CAP `t_cap`, `t_append_blocked`, `t_last_slot_append_noop`, `t_last_slot_payout_inert`: no tree exceeds capacity; at the last slot without a standby op 55 changes nothing and op 41 moves nothing (`G_NEXT_TREE_MISSING`, 194).
  - T-ORDER `t_order_new`, `t_ids_prefix`, `t_order_active`: a new id is always `active + 1` (op 65 only); ids are a prefix `0…n`; `active` moves by one, only at a sealing append.
  - T-FROZEN `t_frozen`, `t_final_root`: a root in a sealed ring stays accepted forever; every ring holds its tree's final root.
  - T-FEE `t_fee_float_matches_contrib`, `t_fee_only_gov`, `fee_dest_key`, `t_fee_dest_never_pda`, `t_fee_dest_not_float`: the Float gains exactly what `contrib` gains (with the op 55 and op 41 fallbacks); only op 66 (governance) changes the fee wallet, only to an on-curve wallet, so no pool PDA (Float included) is ever the fee destination. Conservation with the fee wallet is `b_conservation`.
  - Nullifiers `t_tombstone_kept`, `t_nf_once_across_trees`.
  - Op 56 `t_refund_needs_last_slot`, `t_refund_blocks_append`; liveness `t_open_enabled` (cap ≥ 3, payer holds the shortfall), `t_small_cap_stuck` (cap ≤ 2 deadlocks: test configs only).
  - r29 reviewer: `t_sealed_iff_full` (sealed ⇔ full, capacity > 0), `t_note_count` (`note_count = active·cap + fill`), `t_deposit_fate` (exactly one of append and refund is open), `t_nobody_stuck` (over `Reach`), `t_append_only_active`, `t_open_payer_only`, `t_tree_persists`/`t_open_once`, `t_spend_from_sealed`, `t_setfee_inert`; F-1 `t_fee_credit_plain`, `t_fee_never_blocks`, `t_append_never_blocked_by_wallet`, `t_fee_sink_unique`.
  - F-4 extraction: `tree_cap`, `may_open`, `refund_open`, `fee_route`, `fee_wallet_ok` are copied byte for byte and proved (`extract/lean/PoolPureProofs.lean`, REFINEMENT.md "r29 reviewer F-4"); `zero32`'s byte meaning is not proved.
- **Modelling gaps.** G-R1 (op 66 PDA fee wallet) is fixed at a181cd7 and proved; G-R2 (op 55 under-rent stall) and G-R3 (free sink choice) are closed; G-R4 is closed for the sink; G-R5 to G-R9 remain, with lifecycle.rs lines in REFINEMENT.md, section "V7 rollover and fee destination (c9128a8)".

