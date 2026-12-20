# Refinement table: Lean model → Rust guards

V7 rollover rows (section "V7 rollover and fee destination") cite pool **`a181cd7`** line numbers (the snapshot in `rust-snapshot/` is that commit). V7 B2 rows (marked "V7 1a6b3a6") cite freeze2/pool **`1a6b3a6`** line numbers (the snapshot before); every other row keeps the older numbering described next, which V7 shifted but did not change in meaning.

Rust source: **r3-fix-stake `990df24b25e86a942e236e11c9d20ad73b44611b`** (line numbers below are those of the previous commit `e58efbe`; only the extraction ranges were re-pinned) (freeze-r3 `32d22dd` plus the r3 D1/D3 stake fix; see README, last section). Base text below: **freeze-r2**, `research/push-to-mainnet/freeze2/pool` at commit **5a3b3f4a8106b0e0e429eb14c3ed7495084e0dbf** (Freeze 2: P1a the cache role and cached suites retired, attach releases the whole leftover promise; P1b the capped query mode; P2 a per-session deadline set by op 63; P3a/P3b one fee on every note action and the fee-only spend; P4 CPI signers are not counted; B-10 the pure float and stake cores). The previous pin was reviewer-poolfix `reviewer-reviewer-fixes` @ 9e5f26cb521dedb5132917626086cd705d29b4cc (this repo up to `c12742e`; see `rust-snapshot/HISTORY`). The copy is in `rust-snapshot/` (`git archive 5a3b3f4 pool/program`). Line numbers refer to `rust-snapshot/pool/program/src/lifecycle.rs` (sha256 `89a82e16…3ebd34`) unless they are marked `lib.rs`. Error codes are `Custom(100 + id)`. "RT" means the Solana runtime or a CPI aborts, with no custom code.

The mapping was checked by hand against the code. Rows marked **[machine]** are also machine-checked: the Rust function is copied byte for byte into `extract/pure` (`make-crate.sh`), extracted by Charon and Aeneas, and proved equal to the model's guard or update in `extract/lean/PoolPureProofs.lean` (see "Machine-checked rows" below). Every other row is **hand-mapped**.

The model constructors are the `Step` relation in `lean/LeanPool/Model.lean`.

## Dispatch

| Model | Rust |
|---|---|
| op labels | `lib.rs:165` routes 39–43, 45–56 and 60–63 to `lifecycle::process`. `process` 1767 dispatches: 43 → `create` 1505, 47 → init 837, 48 → `top_up_float` 882, 51 → `withdraw_float` 986, 53 → `deposit` 1260, 54 → init 1209, 55 → `append_pending` 1362, 56 → `refund_pending` 1435, 60 → `set_contribution` 1035, 61/62 → `move_float` 1103, **63 → `set_session_deadline` 1075**, 45 → `reclaim` 2095. 39/40/41/42 share the 14-account path `1786-2058`. |
| `noteTx sid sess k` (k = this transaction's unique signers) | `note_tx` 557 adds `tx_signer_count` 687 once per transaction (`earlier_program_ix` 516); since P4 a CPI caller counts 0 (`below_top` 549). Called for 39/40/41 at 1845. |
| `idle` | Any failing check, plus the idempotent resends (deposit resends 1282-1303, the swept-session close retry, the op 39 resend 1852-1861: G16, `resendOk`). |
| `assign a` (new) | Not a pool instruction: System `assign` by the key holder of `a`. `unassign a` is the reverse (a pool PDA swept back to System). Only op 41 reads `progOwned`, for the bound recipient: `payoutRecord` when it is true, `payoutExit`/`payoutTopup` when false. |
| `payoutRecord sid sess st` (new, 990df24) | op 41 after `G_NOT_FINALIZED`: bound recipient owned by the program and kind not fee-only → `session[LATE_ATTACH_OFF] |= UNPAYABLE_BIT`, return Ok, nothing paid. The deadline check (`G_PIN_EXPIRED`) runs before it. |
| `setPaused signer on` (new, V7 1a6b3a6) | ops 57/58 (`set_paused`, :1123; dispatch :1836-1837; lib.rs:165): exactly 2 accounts and the op byte (152), Config PDA writable (148), governance signs (151, `hgov`); writes Config [180] only. |
| `payoutPauseRecord sid sess st` (new, V7 1a6b3a6) | op 41 after `G_NOT_FINALIZED` and `G_PAUSE_REFUSED` (:2049): kind top-up and `paused(&a[13])` → unless a[8] is this session's status-2 tombstone (V7-B2-L1, Ok without change = `idle`), `session[LATE_ATTACH_OFF] |= PAUSE_REFUSED_BIT` (:2057), return Ok. Deadline, amount cap, `require_payable`, top-up recipient run before it. |
| V7 pause guards | `depositSelf`/`depositRelay.hopen`: `check_entry_open` :1350 (196). `openSession.hpause`: :1661 (196, top-up only). `payoutTopup.hopen` and `payoutRecord.hnp`: the pause branch at :2050 runs first. `hpr` on every payout step: `G_PAUSE_REFUSED` :2049 (197). Op 45 `pause_refused` read :2215; op 42 passes `false` :1883. |

## Deposits (op 53) and their fee rule

| Model | Rust | Code |
|---|---|---|
| `depositSelf` / `depositRelay` / `depositLegacy` split | `relayed` = 8 accounts, `a[7]` signs and ≠ payer 1262-1264 | 157 |
| `depositRelay` `hu0 : u0 ≤ 2` | `birth_sigs = signer_units(a)` 1329 (0 below top level, P4) | — |
| `hpos`, `hbind` | 1268, 1270 | 157, 165 |
| `hpend`, `hseen`, `hlast` | 1281-1303 | 157 |
| `hcap` (tracked + amount ≤ value cap) | `check_value_cap` 450 at 1305 | 162 |
| `hhw` (leaves + pending < high water) | 1309 | 163 |
| `hmin` | 1311 | 166 |
| **`depositSelf` escrows `cfgContrib` on the pending account (P3a)**; `Pending.charged := cfgContrib` | snapshot 1314, record 1342, escrow `charged + k_ceiling` from the payer 1344-1345 (k_ceiling = 0 when self-paid) | — |
| relayed escrow: `charged = cfgContrib`, `budget = ceiling = seen_rent + 5000·4` | 1314-1318, record 1331-1342 | — |
| `ceiling P`, `kDep P u = rent33 + 5000·min(u, 4)` | `deposit_k` 572, `MAX_DEPOSIT_TX` 252 | — |
| **`append` (self, now 5 accounts): `hesc : charged = 0 ∨ charged ≤ bal pend`; `charged` → float + contrib; rest → depositor** | 1362 (doc 1357-1360); five accounts, `check_float` a[4] 1390; `checked_sub(charged)` 1408 (RT InsufficientFunds when short), `credit_contribution` 1410, sweep → depositor 1412 | 159 |
| `appendRelay` (7 accounts): unchanged | `G_DEPOSIT_SIGS` 1396 (Custom 184); `append_split` 648 at 1415; transfers 1416-1423 | 159, 184 |
| `refund` / `refundRelay`: unchanged (the self refund sweeps the whole pending balance, escrowed fee included, back to the depositor) | 1435-1500; self sweep 1478; `refund_split` 653 at 1485 | 157, 176 |

Abstracted away: the `pending`/`seen` byte layouts; PDA derivation; the exact unique-signer counts; how rent is computed (`rent33` is a parameter).

## Sessions

| Model | Rust | Code |
|---|---|---|
| `createStake` | op 43 role 5 path in `create` 1505 | — |
| `drawRole` **`hrole4 : toPhase1 = true`** (role 4, the cache, is retired) | check 27 1509 | 127 |
| `openSession` hring, `hadmit` | `G_UNKNOWN_ROOT` 1601; `admit_new_session` 777 → `admit_t` 748 → `free_after_reserve` 745, called at 1622 **[machine: `admit_t`, `free_after_reserve`]** | 164, 146 |
| **`kindOf`** (top-up / fee-only / direct / relayed) | `classify` 478 (fee-only iff the recipient is the float PDA a[11]) | — |
| **`openSession` `charged := cfgContrib` for every kind (P3a)** | `charged` 602 at 1604 and 1649 | — |
| **`openSession` `hbirth : birthOk`** (top-up: recipient = payer ∧ amount + fee > 0; direct: amount > 0 ∧ fee ≤ amount; relayed: amount > 0 ∧ kMax cap + fee ≤ amount; fee-only: amount > 0 ∧ fee ≤ amount ≤ fee + kMax cap) | `birth_ok` 610 at 1608; `require_payable` 482; `covers_k` 608; `fee_only_range` 621; `kmax = rent_plus_sigs(rent33, tx_cap(suite, 2))` 1607 | 172, 178, `G_ZERO_SPEND`, `G_BELOW_MIN_EXIT`, `G_FEE_ONLY_RANGE`, `G_TOPUP_RECIPIENT` |
| `openSession` hcapc (`CLOSE_SIGS ≤ cap`) | `CLOSE_SIGS = 1` 274; every cap ≥ 72 (`CAP_TX_*` 277-287) | — |
| **`openSession` `hdl` and `deadline := cfgDeadline` (P2)** | Config `DEADLINE_OFF` 95 read at 1649, `deadline_valid` 576 at 1650 (`G_BAD_DEADLINE`), stored `HDR_DEADLINE` 1663, copied by `stamp` to `DEADLINE_TAIL_OFF` 1711 | `G_BAD_DEADLINE` |
| `openSession` `dNf`, `late := (nullifiers dNf).isSome` | nfhash `data[113..145]` 1518; a[8] pinned, `G_BIRTH_NULLIFIER` 1642; `born_late` 1640-1647; `HDR_LATE` 1662, `stamp` 1694 | 185 |
| `drawRole` (fronted rent recorded per role) | `draw_session_reserve` 786 → `draw_t` 754 at 1625 (`short = 0` returns at once: the model's `amt = 0` disjunct); `recorded_fronted` 809 **[machine: `draw_t`]** | 146 |
| **`attach` (op 39): `hpay : payable kind` (P3a), phase-1 rent off `outstanding`, the live balance to the float, and the whole leftover promise released (`reserved −= promise`, `promise := 0`, `hrel`)** | 1846-1922; root pin 1899; declare 1902; declared nullifier 1904; **`require_payable(classify(..))` 1906**; `take_fronted` + sweep 1914-1920; **`release_session_promise` 819 at 1921 → `release_t` 762** **[machine: `release_t`, `return_t`]** | 129, 131, 180, `G_ZERO_SPEND` |
| `Session.late` | `LATE_ATTACH_OFF`; written only by `stamp` at birth; read by op 42 1825 and op 45 2131 | — |
| `resendOk` (G16) | 1852-1861 | 114 |
| **`finalize` (op 40): `ht : slot ≤ born + deadline`, `hmax`, `hpay`, top-up recipient = payer, no owner hypothesis (r3 D1), refuse a paid nullifier, set finalized** | session deadline `deadline_ok` 578 / `session_deadline` 595 at 1956 (`G_PIN_EXPIRED`); 1958; 1962; 1963-1965; check 21 / `G_OWNED_RECIPIENT` 1971-1972 or `G_FEE_ONLY_ACCOUNT` 1969; check 24 1979; flag 1983 | 124, `G_PIN_EXPIRED`, `G_OWNED_RECIPIENT` |
| **`payoutExit` (op 41, sign 0): `hpos` (`G_ZERO_SPEND`), `hpay`, `hown`, `ht` by session deadline; splits `amount` into `toRecip` + `kExit` + `toFloat`; contrib += `toFloat`** | `G_NOT_FINALIZED` 1987; tombstone create 1988-1999; `G_SLOT_RESERVED` 2009; K `payout_k` 644 at 2011-2021 (`G_EXIT_COST` 2016 for relayed only); `split` 631 at 2023; pool debit 2033-2036 (RT InsufficientFunds below pool rent); credits 2037-2040; contributions 2043-2047; status 2 2053 | 169, 177, 178 |
| `kExit`: relayed `r + exitSig`; fee-only `min(r + exitSig, amount − fee)`; else 0 | `payout_k` 644, `split` 631-642 (`to_payer = k.min(room)` 638) | — |
| `exitSig` = 5000·min(txc + CLOSE_SIGS, cap) | `payout_k` 644 with `cap = tx_cap(suite, mode)` 491 (the session's own mode: a relayed or fee-only-with-room birth is mode 2, `born_relayed` 625 / 1714, the same cap as birth's `kmax`) | — |
| **`payoutTopup` (op 41, sign 1): payer pays `amount` into the pool and the fee into the float; `hpay : 0 < amount + fee`; `hown`** | 2024-2031; contributions 2043-2047 | 162, `G_ZERO_SPEND` |
| `hslot` | 2009 | 177 |
| `close` (op 42): unchanged rule `closeForfeit = late ∨ (¬finalized ∧ tombstone names it)` | 1809-1844; `stake_fate(42, ..)` 1828 **[machine: `stake_fate`]**; `release_session_promise` 1831; loop 1834-1842 | 106, 107, 182, 108 |
| `reclaim` (op 45): `htime` with **the session's own deadline**; `stakeBack` unchanged | 2095-2155; `G_RECLAIM_DECLARED` 2116; `lost_race` 2080 at 2132 **[machine: `lost_race`]**; early guard by session deadline 2133-2137 (`G_RECLAIM_EARLY`); release 2138; `stake_fate(45, ..)` 2139 **[machine: `stake_fate`]**; loop 2144-2154 | 186, 181 |
| G3 counters (`recTot`) | `recorded_fronted` 809, `take_fronted` 815 (returns the **recorded** amount, `fronted_return` 808), `return_outstanding` 799 → `return_t` 764 | — |
| ghost `Session.paid` | status 2 at 2053; `PaidOK` ties it to the finalized flag (1983) and the tombstone naming the session (1999) | — |
| **`progOwned`** (state) | the account owner field, read at op 41 only (r3 D1) | — |
| **`Session.unpayable`** | `LATE_ATTACH_OFF` bit 1 (`UNPAYABLE_BIT`); set by op 41 only; read by op 45 into `StakeFacts.unpayable` | — |
| **`birthOk` relayed: `kMax + rent0 + charged ≤ amount`** | `birth_ok`: `G_EXIT_COST` then `G_EXIT_RENT` | 178, 195 |

Abstracted away: the session byte layout; role sizes and `rest_of_session_rent` 738; the multi-call grow of op 43; the STARK verifier (`P.verify` is opaque); the query/setup ops 20-36; and the query mode. **Cap:** the model keeps one per-session `cap`, fixed at birth. A relayed or fee-only-with-room birth is mode 2 (1714), its `kmax` uses `tx_cap(suite, 2)` (1607), and op 41 uses `tx_cap(suite, mode)` of the same session; for every other kind K is 0 (direct, top-up) or clamped to `amount − fee = 0` (fee-only without room), so K does not depend on the cap. Birth checks K with the full `rent33` and the whole cap, payout with `funded ≤ rent33` and `min(txc + 1, cap)`, so the birth check is the conservative one (`g_exit_cost_ok`).

## Float, contributions, governance

| Model | Rust | Code |
|---|---|---|
| `topUp` | op 48 882 | — |
| `moveSchedule` / `moveCancel` / `moveActivate51` | 51: `withdraw_float` 986 (slot 998, cancel 1004, activate 1009-1018) | 153, 154, 150, 174 |
| `moveActivate61`: take = min(contrib, float − floor − reserved) > 0 | `move_float` 1103 → `gov_float_amount` 767 (kind ≠ 62) at 1139 **[machine: `gov_float_amount`]** | 173 |
| `moveActivate62`: `reserved = outstanding = 0`; float − floor and the pool surplus move | `gov_float_amount` (kind 62) at 1139 **[machine]**; `pool_surplus` 469 at 1143 | 173 |
| timelock `P.timelock = 172800` | `CAP_TIMELOCK_SECS` 111 | — |
| `setContrib*` | `set_contribution` 1035 | 175 |
| **`setDeadlineSchedule` / `Activate` / `Cancel` (op 63)**: schedule a value in [750, 9000] (replacing any pending one), activate after 48 h with the bounds checked again, cancel | `set_session_deadline` 1075 → `deadline_change` 581: action 0 583, action 1 584-589 (`G_NO_PENDING_CAP`, `G_TIMELOCK_ACTIVE`, `G_BAD_DEADLINE`), action 2 590; governance signer `check_governance` 471 | `G_BAD_DEADLINE`, 153, 154 |
| `dlMin = 750`, `dlMax = 9000` | `DEADLINE_MIN_SLOTS` 102, `DEADLINE_MAX_SLOTS` 103 | — |
| `tick`, `donate` | Clock sysvar; a System transfer can credit any account | — |
| `Init` (now also `cfgDeadline` in bounds, no pending deadline) | ops 47 837 (default contribution 864, default deadline `DEADLINE_MAX_SLOTS` 865) and 54 1209 | — |

Not modelled: ops 49, 50 and 52 (config only); `valueCap` and `maxPub` are taken as given.

## Machine-checked rows (Aeneas)

`extract/make-crate.sh` copies lifecycle.rs lines 151-154, 233, 262, 378, 474-477, 968-998 and 2442-2460 at `a181cd7` (958-988 and 2420-2438 at `276b5b3`; 120-123, 202, 231, 336, 390-393, 775-805 and 2153-2171 at `1a6b3a6`; 115-118, 195, 224, 324, 378-381, 754-784 and 2094-2111 at r3-fix-stake `990df24`; 318, 372-375, 745-775 and 2074-2090 at `5a3b3f4`) byte for byte into `extract/pure/src/lib.rs`. The only hand-written Rust there is a three-line stand-in for `ProgramError` (the two variants the copied code names) and the `ProgramResult` alias. Charon and Aeneas extract it to `extract/lean/PoolPure/PoolPure.lean` (checked in, compared on every `run.sh`). `extract/lean/PoolPureProofs.lean` proves, for all u64 inputs:

| Rust function | Model row it now machine-checks | Theorem |
|---|---|---|
| `valid_suite` 372 | the suites op 43 and op 41 accept (3, 28, 0) and (4, 42, 0) | `valid_suite_spec` |
| `free_after_reserve` 745 | `openSession.hadmit` | `free_after_reserve_spec` |
| `admit_t` 748 | `openSession.hadmit` and the updates `reserved + rest`, `outstanding + short` | `admit_t_spec` |
| `draw_t` 754 | `drawRole.hdraw` (amt > 0 case) and the updates `reserved − amt`, `outstanding + amt`, `promise − amt`. One edge, stated in the theorem: `floor.saturating_add(reserved)` also accepts `lamports = u64::MAX` when `floor + reserved` overflows (no account can hold that much) | `draw_t_spec` |
| `release_t` 762 | `hrel` and `reserved − promise` (attach, close, reclaim) | `release_t_spec` |
| `return_t` 764 | `hout` and `outstanding − recTot` (attach, close, reclaim) | `return_t_spec` |
| `gov_float_amount` 767 | `moveActivate62` (`hres`, `hout`, float − floor) and `moveActivate61` (`htake`, the take) | `gov_float_amount_spec` |
| `lost_race` 2080 | `lostRace` (the attached/other-session part) | `lost_race_spec` |
| `stake_fate` 2085 | `stakeBack` (op 45) and `closeForfeit` (op 42), the model functions themselves (the proof file imports LeanPool) | `stake_fate_reclaim`, `stake_fate_close` |

Each theorem says the function never fails (no panic, no overflow abort) and gives `Ok` exactly when the model's guard holds (plus no u64 overflow, which the model's unbounded naturals do not need), with the model's values. The `stake_fate` and `lost_race` theorems take the model's `State` and `Session` (the extract project builds `LeanPool.Model` from `../lean`) with the tombstone at status 2, the only status a reachable state holds (op 41 writes 1 and then 2 in one instruction, lifecycle.rs 1997/2054). Axioms: `extract/axioms.txt` (the standard three only).

What stays hand-mapped: that each handler calls these functions with the right account fields (for example that `admit_new_session` passes the float's lamports and Config's floor), the transfers themselves, and every row without the tag.

## Property → code

| Property | Theorem | Rust it rests on |
|---|---|---|
| (a) no double spend | `a_paid_nodup`, `a_log_only_payout`, `a_pool_debit` | tombstone create 1988-1999, status 2003/2053 |
| (b) conservation | `b_conservation`, `b_pool_ledger`, `b_flow_ops` (Model `exit_split`: recipient + K + float = amount for every kind) | 2023-2050, 1408-1423, 1478-1500 |
| (c) payout root pinned | `c_payout_pinned` (now with the session deadline), `c_ring_is_history` | 1899, 1954 |
| (d) float covers the reserve | `d_float_covers_reserve`, `d_gov_keeps_reserve`, `d_migrate_only_idle` | 748-775 **[machine]** |
| (e) the float moves only after the timelock | `e_float_debit`, `e_contrib_debit` | 1013, 1133 |
| (f) deposits bound and paid once | `f_deposit_bind`, `f_deposit_once`, `f_append_bound`, `f_leaf_sources` | 1270, 1281-1303, `notetree_append` 421 |
| (g) fee rule | `g_exit_split` (restated per kind), `g_exit_cost_ok` (now for `kind = relayed`), `g_exit_payable` (new), `g_contrib_bounded`, `g_dep_append_split`, `g_dep_cancel_split`, `kDep_le_ceiling` | 602-656, 1604-1608, 2011-2047 |
| stake economics (new) | `Economics.lean`: `fateBack`, `e_reclaim_fate`, `e_close_fate`, `e_stake_fate`, `e_forfeit_iff`, `e_f1_unpaid_attached`, `e_recorded_back`, `e_recorded_removed_back`, `e_record_fires`, `e_recorded_step`, `e_recorded_forever`, `e_toggle_closed`, `e_unrecorded_forfeits`, `e_owned_finalize_fires`, `e_unfinished_forfeits`, `a2_relayed_recipient_rent` (r3-fix-stake; `e_f1_counterexample` removed, see README), `e_honest_payout_fires` | 1828, 1972, 2080-2090, 2132-2139 |
| G1–G21 | as before (`Theorems.lean`, `Findings.lean`); `g21_rust_timeout` is now "every reachable session's deadline is in [750, 9000]" | see the history section |

## What changed in the model for freeze-r2, and why

| Change | Rust | Properties whose statement or proof changed |
|---|---|---|
| `Params.timeout` → per-session `Session.deadline`, `Params.dlMin/dlMax`, `State.cfgDeadline/pendDeadline`, op 63 steps | P2: 576-595, 1075, 1649-1650, 1711, 1956, 2133-2137 | (c) `c_payout_pinned`, G1/G3/G8/G17/G21 statements (`born + deadline`); `g8_release_all` ticks past `dlMax` and uses `SessOK`'s bounds; `g21_rust_timeout` restated; `Init`/`init0` gained the two fields |
| `kindOf`, `birthOk`, `payable`, `kMax`, `kExit` by kind, `toRecip`/`toFloat`; fee on every kind | P3a/P3b: 478-486, 602-656 | `SessOK` (birth rule), `pool_step`, `float_step`, (g) `g_exit_split`, `g_exit_cost_ok`, `g12_relayer_net` (hypothesis `kind = relayed` instead of `recipient ≠ payer`) |
| `payoutExit`: amount > 0, the split goes through `toRecip`/`kExit`/`toFloat` | 484, 2023-2047 | (b) through `exit_split` |
| `payoutTopup`: the fee is paid into the float | 2031 | (b), (e) contrib |
| `finalize`/`payout` refuse a program-owned recipient (`progOwned`, `assign` step) | 1971-1972 | none of (a)-(g); it is what makes the F-1 counterexample possible (`Economics.lean`) |
| `attach`: `require_payable`; whole promise released | 1906, 1921 | `float_step`, `acct_step` (the promise leaves `reserved`) |
| `drawRole` only before attach | 1509 | `sess_step`-style proofs (the post-attach branch is now unreachable) |
| `depositSelf` escrows the fee; self `append` pays it to the float | 1314, 1344, 1408-1410 | `float_step`, `pool_step`, `pendNN`, (e) `e_contrib_debit` |
| Init deadline | 865 | `init0_ok` needs `dlMin ≤ dlMax` |


_History: the sections below are kept from the 9e5f26c version of this file. Their line numbers refer to the 9e5f26c snapshot (git `c12742e`), not to 5a3b3f4. Where freeze-r2 changed the rule, the tables above are current._

## Gap status at 9e5f26c

The severities are my rating and have not been reviewed. The G8–G13 traces at be7608c are in git history (`f4eb6f1`); the G14–G16 traces at 8a96b14 are at `f9596fa`; the G17 trace at 8a99bc2 and the G18/G19 traces at 64aefd4 are in this file's previous versions (`422f259`).

| Gap | Status at 9e5f26c | Lean |
|---|---|---|
| G8 donation locks a session | **Fixed** (3548edd). Close 1613 and `sweep` 1544 skip a System-owned role. | `g8_close_fires`, `g8_donation_left_in_place`, `g8_release_all` (from every reachable state some continuation removes every session and returns `reserved = outstanding = 0`), `g8_no_lock`. |
| G9 reused digest gets the stake back | **Fixed** (536b3a2). Op 40 sets `META_OFF+159` (1748) and refuses a paid nullifier (1744); op 45 needs `paid_here` (1887); op 42 forfeits when the tombstone names this session but it never finalized (1602). | `g9_reclaim_stake_back`, `g9_close_stake_back`, `g9_unpaid_forfeits`, `g9_reused_digest_reclaim`, `g9_reused_digest_close`, `g9_paid_gets_stake` (now uses `LateOK`: a paid record is not late), `g9_tombstone_kept` |
| G10 deposit K clipped | **Fixed** (643b477). Op 55 refuses more than 4 units (`G_DEPOSIT_SIGS` 1209); op 56 counts ≤ 2 + 2. | `kDep_exact`, `g10_each_unit_paid`, `g10_append_k_exact`, `g10_cancel_k_exact` |
| G11 K goes to the stored relayer whoever paid | **Open by design** (the program cannot see the fee payer). Bounded. | `g11_g13_overpay_bound`: at most 20,000 lamports over the seen rent per deposit (`g11_g13_rust_cap`). |
| G12 withdrawal K misses signatures and close | **Fixed** (022c016). `note_tx` counts unique signers (516); K adds `CLOSE_SIGS` (1779). | `g12_exit_sig_bounds`, `g12_relayer_net`. The cap clip stays by design: `design_exit_k_clipped`. |
| G13 cancel charges the relayer's signatures | **Open by design**, same cause as G11. | `g11_g13_overpay_bound` |
| G14 late session gets the stake back as a lost race | **Fixed** (ca65c10, moved to birth by 7192aa4). A session born while its declared nullifier already has a status-2 tombstone is late (1463-1468, 1486, 1532); op 45 returns a lost-race stake only when not late (1895); op 42 forfeits when late (1604). | `g14_born_late_no_stake`: a late record stays late on every path until the one step that removes it, op 45 (any caller hash) and op 42 forfeit while it lives (`g14_late_forfeits`), and the removal leaves the payer's wallet unchanged (`g14_late_removal`). `g14_attach_first_keeps_stake` unchanged in meaning. `LateOK`: late ⇒ not finalized and the declared nullifier has a tombstone. |
| G15 CLOSE_SIGS prepaid without a separate close | **Open (Info)**, unchanged. At most 5,000 lamports (1779). | bounded by `g12_exit_sig_bounds` |
| G16 resend uses the old "gone" test | **Fixed** (c9a22e2). Check 14 on the resend is owner-only (1635-1637). | `g16_resend_ok` (every reachable attached session passes it, whatever was donated), `g16_resend_after_donation` (a positive donation to the closed phase-1 PDA: the new check passes, the old three-part check refuses), `g16_program_owned_refused` (a program-owned phase-1 role is refused), `g16_program_owned_unreachable` (that state is not reachable for an attached session; `LateOK` part 2). The resend is still `idle` plus `noteTx` in the model. |
| G17 owner in setup loses its stake to a copier | **Fixed** (7192aa4), **narrowed by e78165b**. `late` is fixed at birth from the declared nullifier, and op 39 refuses a statement whose nullifier differs from the declared one (1681). Op 39 does not read the tombstone, so an owner born before the payout attaches after it and is still not late. Since e78165b the owner must attach first: an unattached owner lost no race. | `g17_paid_during_setup`: a session born with no tombstone for its declared nullifier is not late while it lives; once another session pays that nullifier, an attached one gets its stake back from anyone's op 45 (`g17_owner_reclaim`) and its op 42 (`g17_owner_close`), and an unattached one gets it after any attach (`g17_owner_attach_then_reclaim`; the payout cannot block that attach, `g17_attach_ignores_tombstones`). Every removal returns the stake except an op 45 on a never-attached session (`g17_removal_returns_stake`). |
| G18 session without input declares someone else's nullifier (BRIEF8 Q1) | **Fixed** (e78165b). `lost_race` needs `bound_flag` (1871), so only an attached session gets a lost-race refund. | `g18_unattached_forfeits` (op 45 forfeits an unattached stake for every hash), `g18_unattached_removal` (removing an unattached session is its payer's op 45 or after the deadline, and the payer's wallet is unchanged), `g18_never_attached_no_stake` (along every execution), `g1_reclaim_guard`. |
| G19 unattached session forfeits through a wrong hash | **Fixed** (e78165b). Op 45 refuses any hash but the declared one (1864, Custom 186), full size or partial. | `g19_outcome_fixed` (two op 45s that remove the same session from the same state end in the same state), `g19_no_wrong_hash_forfeit` (if the declared hash returns the stake, every op 45 does). In the model the G18 fix alone already implies both (checked on a scratch copy with the bound-only pin); the pin is defense in depth. |
| G20 attached copies hold float and get their stakes back | **New, Medium-Low** (my rating). See below. | `g20_attached_hold_free` |
| G21 unattached session holds float until its deadline | **New, Low** (my rating; it is the price G18's fix sets). See below. | `g21_unattached_hold`, `g21_rust_timeout` |

Mutation check of the Lean side at 9e5f26c (scratch copy, not committed; `lake build` per mutant). Every mutant below breaks the build; the first failing theorems are listed.

| Mutant | First failures |
|---|---|
| `lostRace` without `attached` (G18 reverted in the time guard) | `g1_reclaim_guard`, `g9_reclaim_stake_back`, `g9_unpaid_forfeits`, `g17_owner_reclaim`, `g17_removal_returns_stake`, `g18_unattached_removal` |
| `stakeBack` lost-race disjunct without `attached` (G18 reverted in the refund) | `g9_reclaim_stake_back`, `g17_removal_returns_stake`, `g18_unattached_forfeits` |
| both of the above (the 64aefd4 rule) | the union of the two rows |
| `hbind` back to bound-only (G19 reverted) | `g1_reclaim_guard`, `g3_reclaim_fires`, `g9_reused_digest_reclaim`, `g17_owner_reclaim`, `g17_removal_returns_stake`, `g19_outcome_fixed`, `g19_no_wrong_hash_forfeit` |
| `hbind` dropped | same as bound-only |
| `stakeBack` without its `nfh = dNf` test | `g9_reclaim_stake_back` only (its hypothesis is the weaker bound-only one; on the step the test is redundant, like the Rust `g17-reclaim-late-unbound` row) |
| attach also requires no tombstone on `dNf` | `g17_attach_ignores_tombstones` |
| birth `late := false` / `late := true` | `late_step` (Invariants, `LateOK`) |
| `stakeBack` without `!late` | `g9_reclaim_stake_back`, `g14_late_forfeits` |
| `closeForfeit` without `late ||` | `g14_late_forfeits` |
| `AltStep` without the freshness clause | `alt_never_late`, `alt_of_no_birth`, `alt_fresh_birth` |

Two caveats. A first failure can be a proof script that no longer fits rather than a false statement. For G19 I checked semantics: with the bound-only pin, `g19_outcome_fixed` and `g19_no_wrong_hash_forfeit` re-prove with a proof that case-splits on attach (axioms `[propext]`), so in the model the G18 fix alone already gives G19. The 64aefd4 model (both reverted) proved the opposite (`g19_wrong_hash_after_deadline`, commit `422f259`).
## New gaps at 9e5f26c

Figures are from the BRIEF9 runs in `rust-snapshot/REPORT-REVIEWER-FIXES.md` (localnet harness): stake 34,326,720 lamports; float held per live T192 session 872,449,920 (A4, where the 4th session gets Custom 146); validator float about 8.0 SOL; 317-328 counted transactions per full withdrawal. A slot is taken as about 400 ms, so `TIMEOUT_SLOTS` = 9,000 is about one hour. Costs below are lamports the griefer does not get back; the model has no transaction fees, so the fee parts are arithmetic, not theorems.

### G20 (Medium-Low): attached copies of one note hold float, and every loser gets its stake back
- **Where:** op 39 needs only a valid proof whose nullifier is the declared one (1681), and any payer key can open a session for the same input digest. Op 45 `lost_race` (1871-1879) then returns every attached, not-late loser's stake (1895), and anyone can send it at once after the payout.
- **Trace:** griefer G deposits one note N and makes one proof. G opens k sessions with k payer keys, all declaring hash(N), uploads the same input and runs setup and op 39 on each. Each holds 872,449,920 of the float's reservation. Just before the deadline G pays N with one session (its own recipient gets the money back). The other k−1 are lost races; anyone's op 45 returns their stakes. G repeats with a new note.
- **Cost:** per copy, the transaction fees up to attach. That is at most 328 × 5,000 = 1,640,000 lamports (the full withdrawal count; the pre-attach share is lower and was not measured). Holding about 9 sessions (an 8 SOL float) costs at most about 16.5M lamports per hour (≈ 0.40 SOL per day), plus one real proof and one deposit cycle per hour. That is about 0.19% of the held amount per hour, at least 20× cheaper than G21.
- **Effect:** liveness only. No principal moves, and honest users get `admit_new_session` refusals (Custom 146) while the float is held.
- **Lean:** `g20_attached_hold_free`: an attached, not-late session whose declared nullifier another session paid is released by anyone's op 45, which returns its whole stake and its whole promise. Nothing bounds the number of such sessions per nullifier.
- **Why the program cannot tell owner from copier:** both hold the same valid proof. Any rule that refunds the G17 owner after attach also refunds a copy.
- **Options (owner):**
  - (a) Accept it, and size or top up the float. The attack cost grows linearly with the float.
  - (b) Keep a time-proportional part of a lost-race stake, for example `stake · held_slots / TIMEOUT_SLOTS`, in the float. Honest copied owners would pay that too.
  - (c) Give an attached session a shorter deadline to reach op 40. A copy cannot finalize once another session paid (check 24), so this caps the hold, but it also caps honest proving time.

### G21 (Low): an unattached session holds float until its deadline, for exactly one stake
- **Where:** birth accepts any declared hash (1333, `g18_birth_any_nullifier`). Since e78165b an unattached session lost no race, so before the deadline only its payer can remove it (1880-1884, Custom 181), and every removal forfeits the stake (1887, 1892-1897).
- **Born-late copier (the BRIEF9 Q2 case):** a session born after its declared nullifier was paid and never attached is one instance. At 64aefd4 anyone could evict it at once. Now it holds until the deadline, like any unattached session.
- **Cost:** one stake (34,326,720) per session per hold of up to 9,000 slots. That is 3.9% of the 872,449,920 held per hour. Filling an 8 SOL float (about 9 sessions) costs about 0.31 SOL per hour (≈ 7.4 SOL per day), plus a few birth fees. The forfeited stakes go to the float, so its capacity grows by about 0.31 SOL per hour of attack.
- **What it does not cost:** a real note. The declared hash can be 32 arbitrary bytes. Nothing in the program needs one until op 39.
- **After the deadline:** anyone may sweep (`g3_reclaim_fires`), but the sweeper earns nothing (the stake goes to the float). The hold ends only when a keeper sends op 45.
- **Lean:** `g21_unattached_hold`, proved for any declared hash, late or not:
  1. Before the deadline, an op 45 by anyone but the payer does not remove the session.
  2. After the deadline, anyone's op 45 removes it and releases exactly its promise and recorded fronting.
  3. Every removal leaves the payer's wallet unchanged.
  `g21_rust_timeout` is 9,000.
- **Options (owner):**
  - (a) Accept: one stake per hour per session is the price that G18's fix set.
  - (b) A shorter attach deadline. Anyone may sweep a session that has not attached within T_attach slots, which needs a measured setup time.
  - (c) A larger stake for sessions that are not yet attached.

### Refuse-at-birth alternative ("op 43 refuses to create a session on an already-paid nullifier")
- **Model:** `AltStep` is `Step` plus "every session this step creates declares a nullifier with no tombstone yet". `AltReach` is the reachable set under it.
- **G9, G14, G17 not broken:**
  - `alt_reach` (AltReach ⊆ Reach): every safety theorem over `Reach` holds unchanged, including G9, G14, G17, G18, G19 and (a) to (g).
  - `alt_never_late`: no session is ever late, so G14's late-born copier cannot exist. `g14_*` still hold but become vacuous, and the late byte, `!late` (1895) and `late ||` (1604) become dead code.
  - `alt_g17_owner_attach_then_reclaim`: the G17 owner path (born before the payout, attach after it, anyone's op 45 returns the stake) runs entirely in alternative steps. `alt_of_no_birth` and `no_birth_of_removal` show that op 39, 42 and 45 are always allowed.
- **Does not close every remaining stake/float griefing path:** `alt_fresh_birth` shows that any birth on a nullifier with no tombstone is still allowed.
  - G21 is untouched. The griefer declares an unpaid or random hash instead of a paid one, at the same cost (one stake per hold).
  - G20 is untouched. The copies are born before the payout.
  - The only path it removes is the born-late copier, and G21 already offers that griefer the same hold at the same price.
  - So the alternative changes no griefing economics. Its value is simplification: it removes the late-flag machinery. It is not a security gain.
- **Side effects:**
  - An honest owner whose note a copier already paid is refused at birth. That is harmless, because the note went to its recipient.
  - A stake created in an earlier transaction is recovered by the payer-signed op 45 no-session branch (1853-1855).
  - It is one more birth refusal code for the SDK, whose `review.ts` already checks status 2 before birth.

### Checked and not gaps (9e5f26c)
- **Late cannot be forced on an honest session:** `late` is set only at birth and needs a status-2 tombstone at a[8], which `G_BIRTH_NULLIFIER` (1465) pins to the declared hash, and op 39 then requires the statement's nullifier to equal that hash (1681). Only op 41 writes status 2, in the same instruction that creates the tombstone (1754-1820). A payout after birth cannot change the byte (`g17_declared_fixed`).
- **Late byte and declared hash placement:** `LATE_ATTACH_OFF = TX_COUNT_OFF + 2` (133) is inside the tail padding; `note_tx` (482) and `stamp` (1530) write only the u16 at `TX_COUNT_OFF`, and the fronted amounts start at `TX_COUNT_OFF + 8` (135). The header fields `HDR_NF` 96..128 and `HDR_LATE` 128 do not overlap the other header fields (`HDR_TX` 94), and `stamp` clears the header end and the partial-fronted marker after copying them (1535-1536). Op 39 no longer writes the byte; a resend does not either. Grow calls of op 43 ignore a[8].
- **Late and G9 together:** a session re-created on a digest that already paid is born late (its own tombstone exists at birth). Its stake was already forfeit under G9, so nothing changes. A late session can never finalize (op 40 check 24, 1744), so `paid_here` is false for every late session; `LateOK` records this.
- **Partial sessions:** an op 43 that stops before full size leaves a session with `data_len != SESSION_BYTES`; op 45 forfeits its stake and anyone may sweep it (1880, 1887), now only with the declared hash from the header (1834, 1864). Every program-owned session has that header: the first chunk is `GROW` = 10,240 bytes (152) ≥ `HDR_END` = 129 (252), so the `None` branch of `declared_nullifier` (1834) does not occur for an existing session. The model's `openSession` is atomic (the client creates and grows in one transaction), so this is out of the model; it only hurts the payer that left it partial.
- **G16 resend is counted:** `note_tx` runs before the op 39 branch (1622), so a resend that now succeeds after a donation adds this transaction's signers to `txc`. Each counted signer costs its fee payer 5,000 and adds 5,000 to K, the same as any other counted transaction (G12, cost-neutral up to the cap). Resends without a donation were already counted at 1456252. The model's `noteTx` step already allows any count.
- **Finalized flag (op 40/42/45):** set only by op 40, which refuses a paid tombstone (1744) and checks the deadline (1730). It is never cleared; a re-created session at the same address is a new account with the flag 0. `PaidOK` proves: finalized ∧ tombstone names the session ⇒ paid, and paid ⇒ finalized ∧ tombstone names it.
- **"System-owned role is gone" skip:** leaving a System-owned donation in place moves no lamports the program counts (`g8_donation_left_in_place`), and the recorded table still releases the session's own counters, so `reserved`/`outstanding` stay exact. The reclaim loop still uses the old three-part test at 1902, but `sweep` returns early for System-owned roles (1544), and `take_fronted` there needs program ownership (1910), so it behaves the same. Op 42 and the op 39 resend now use the owner-only test.
- **Units counter:** only op 53 writes the stored count (2); op 55 adds once per transaction and reverts above 4.
- **Extra signers on a withdrawal:** each counted unique signer adds 5,000 to K and costs its fee payer 5,000, so they are cost-neutral up to the cap.

### Abstraction notes (not gaps)
- **G19 pin and status 1:** with the pin, a[8] is the declared nullifier in every branch, so the `mine && status != 2` sweep of a[8] (1897) can only touch this session's own declared tombstone.
- **Status-1 tombstones:** op 41 creates the tombstone and promotes it in the same instruction (1754-1820), and op 40 no longer creates one, so status 1 never persists. The model leaves status 1 out. The birth late test reads status 2 only (1463-1468), and op 45's `lost_race` also accepts status 1 (1876); both agree while status 1 never persists.
- **Phase-1 roles:** the model has one `.phase1` account and one `p1Open` flag for roles 0, 1 and 2. The Rust checks each of the three (1635-1637). Op 39 closes all three together, so they agree.
- **Rent:** rent amounts and role sizes are free numbers in the model, so it allows every value the Rust computes.
- **Byte layouts:** byte layouts, PDA derivation, signer and writable flags, u64 overflow and check order are outside the model.

## V7 rollover and fee destination (c9128a8)

Line numbers are `rust-snapshot/pool/program/src/lifecycle.rs` at the unified pool `c9128a8` (program content = pool `0c16319`; on top of `a181cd7`/`276b5b3`/`ac4a6e6`; commits `c0551f4` rollover, `5e178b9` fee destination, `a181cd7` r28 L1 op 66 key-wallet policy and L2 op 55 Float fallback, `600b2df` r29 reviewer L-3 fee wallet re-checked at every credit (`wallet_cannot_take`) plus the `rehearsal` feature, `0c16319` devnet PDA table). Codes are `Custom(100 + id)`.

| Model | Rust | Code |
|---|---|---|
| op labels `.openTree`, `.setFeeDest` | `lib.rs:160` `lifecycle_op` adds 65, 66; dispatch :2152-2153 | — |
| `canPush t` (append guard on the active tree) | `notetree_append` :568-579: `st == 0` (`G_NOT_ACTIVE_TREE`), `next < cap` (`G_TREE_FULL`), last slot needs `standby == 1` (`G_NEXT_TREE_MISSING`) | 199, 163, 194 |
| `Tree.push`, `nextActive` | :580-612: frontier append, new root at the ring head, `note_count` + 1; at `new_next == cap` state = SEALED_FULL and `Pool.active = id + 1` (:606-611) | — |
| `append` / `appendRelay` `htree` (active tree) | op 55 :1720-1731: `Pool.active` read, trailing tree account iff `active != 0`, `check_tree(..) == active` | 199 |
| `append` / `appendRelay` `sink`, `hdet : sink = feeSink P s b charged` (`hsink : feeOk41` follows, `feeSink_ok`), `contrib + feeC sink charged` | `append_fee_sink` :889-898 (Float while zero, else exactly the Config wallet, writable; the Float is always passed and checked), `credit_append_fee` :900-903 (wallet unless `wallet_cannot_take` :881-885: not System-owned, holds data, or under `rent0` after the credit; else the Float, counted), called at :1758 (self; `b` = pre-state) and :1770 (relayed, after K to the relayer and the refund to the payer at :1768-1769; `b` = after those two) | 198 |
| `payoutExit` / `payoutTopup` `htree` | op 41 :2319-2324: `check_tree(a[12], writable)`, `Pool.active == tree_id` (op 40 skips it) | 199 |
| `payoutExit` / `payoutTopup` `sink`, `hdet : sink = feeSink P s b fee` | `fee_sink` :867-877 / `fee_route` :857-865 (wallet, or the Float when `wallet_cannot_take` :881); called at :2415 after the nullifier rent (`b` = pre-state plus that transfer, :2390), contributions only when `sink.is_none()` (:2436) | 198 (wrong or read-only account only) |
| `feeSink`, `State.plain`, `Step.replumb` | `wallet_cannot_take` :881-885: owner ≠ System or `data_len ≠ 0` → Float; `lamports + fee ≥ FEE_WALLET_SURE` (:142, 10^7 ≥ rent0) → wallet; else wallet iff `lamports + fee ≥ rent_min(0)`. `plain` = System-owned and data-less; `replumb` is the key holder's System `assign`/`allocate`/re-create | — |
| `openSession` `hring : s.trees k = some t ∧ root ∈ t.ring` | op 43 role 3 :1914 (`check_tree`, any valid tree), :1951-1956 (`notetree_contains_root` :555, `G_UNKNOWN_ROOT`); op 40 :2319 (any tree) | — |
| `refund`/`refundRelay` `hfull : refundOpen s` | op 56 :1804-1815: active tree (`check_tree == active`), `refund_open` :553 | 176 |
| `openTree` | `open_next_tree` :1356-1392: active tree valid (`check_tree == active`, :1362), unsealed (:1365), `may_open` :550 (:1366), new PDA `[b"notetree-r4", id LE]` System-owned and empty (`G_BAD_NEW_TREE` :1372), payer funds the rent shortfall (:1374-1375), new tree: empty root at ring slot 0, same cap `cap_raw` (:1363-1367, :1378-1389), `standby = 1` on the active tree (:1390) | 199, 200, 201 |
| `setFeeDest` `hgov`, `hok : ∀ w, d = some w → P.onCurve w ∧ s.plain w = true` | `set_fee_destination` :1400-1413: 33 bytes; 2 accounts for zero, 3 otherwise (:1403); Config writable, governance signs; a nonzero address must be the passed 3rd account, System-owned, data-less, on the ed25519 curve (`fee_wallet_ok` :1417, checked at :1409) | 198 |
| `Params.onCurve`, `pdaAddr`, `pdaNotKey`, `floatPda` | `fee_wallet_ok` :1417 (the curve probe): a PDA is off the curve by construction (`create_program_address`), so no model PDA address is on the curve; `pdaNotKey` is that fact as a parameter field (not an axiom) | — |
| `Init` `tree0`, `trees`, `active`, `fee` | init writes tree 0 with id 0 and `Pool.active = 0`; Config fee wallet zero | — |

Modelling gaps (honest labels: these are differences, not proved properties of the Rust):

- **G-R1 (fixed at a181cd7, proved in the model).** Op 66 used to accept program-owned PDAs outside a refusal list (276b5b3 `fee_dest_allowed`). Since a181cd7 a nonzero fee wallet must be a System-owned, data-less, on-curve account (`fee_wallet_ok` :1417). Model: `Step.setFeeDest.hok` requires `P.onCurve` and `plain`; `fee_dest_key` (every reachable fee wallet is on the curve; r29 F-1: only the static half is invariant), `t_fee_dest_never_pda` (it is never the address of any model PDA: Float, pool, session roles, stake, nullifier, pending, seen, any note tree) and `t_fee_dest_not_float`. Residual abstraction: `onCurve` is abstract and the curve fact is the `pdaNotKey` parameter field; "System-owned, data-less" is now the state field `plain` (r29 F-1). The program id and the instructions sysvar are not model accounts (they fail System-owned in the Rust).
- **G-R2 (closed at a181cd7).** Op 55 now falls back to the Float, counted, when the fee wallet would stay under rent (`credit_append_fee` :900-903, `wallet_under_rent` :881), so an under-rent wallet no longer stalls appends. Model: op 55 takes the same `feeOk41` sink as op 41; `t_fee_float_matches_contrib` and `b_conservation` cover it. Rent itself stays abstract (either sink is allowed while a wallet is set), so the model allows more.
- **G-R3 (closed at c9128a8, r29 F-1).** The sink is a function of state, `feeSink` (`wallet_cannot_take` :881-885, `FEE_WALLET_SURE` :142), for both ops; a re-created program-owned or data-holding wallet gets nothing and never refuses the op (`t_fee_credit_plain`, `t_fee_never_blocks`, `t_append_never_blocked_by_wallet`; `e_honest_payout_fires` needs nothing about the wallet). Residuals: the u64 overflow of `lamports + fee` (`OVF`, :883) is not modelled (no balance reaches 2^64); a zero fee's sink differs by name only (op 41 names the wallet, op 55 runs the probe), and moves nothing.
- **G-R4 (closed for the sink; account list abstract).** The model's sink is now fixed by `hdet`. Refusal 198 (`G_FEE_DEST`) remains only for a caller who passes the wrong account or a read-only one for the configured wallet (`fee_route` :859, op 55 :894); the model, like every other account-list check, leaves that to the caller and models the honest list.
- **G-R5 (model allows more).** `payoutRecord` and `payoutPauseRecord` have no tree guard; the Rust runs the active-tree check (:2319-2324) before the record branches (:2367-2382).
- **G-R6 (abstraction).** Tree account validation (`check_tree` :536-548, PDA seeds, `G_BAD_NEW_TREE` :1372) is the tree map entry existing or being `none`.
- **G-R7 (not modelled).** `sealed_slot` (written at :609) and the per-tree `count` (:596-597); op 65's rent shortfall is an arbitrary `short` the payer must hold (`hfund`, r29 F-2); `tree_cap` :530 (a stored 0 reads as `TREE_CAPACITY`) is machine-checked below.
- **G-R8 (abstraction).** Op 43's root check on the passed tree account (:1914, :1951-1956) is not repeated at `attach`; the model pins the root at `openSession` (`SessRingOK`).
- **G-R9 (abstraction).** The pending counter lives on tree 0 (`NT_PENDING_OFF`, op 55 :1722-1724); the model's `pendingCount` is global. Every tree has `cap = P.capacity` (invariant `TreeOrd.cap`); the Rust copies `cap_raw` at op 65 (:1363-1367, :1386), same result. A `rehearsal` build (devnet/localnet only, refused with mainnet-beta by `compile_error!` :72-73) writes `REHEARSAL_CAP = 64` into tree 0 at init (:1578-1579): that is the model with `P.capacity = 64`, which every rollover theorem covers (`t_nobody_stuck` needs capacity ≥ 3).

### r29 reviewer F-4: machine-checked rollover/fee helpers (c9128a8)

`make-crate.sh` also copies lines 68 (`NT_CAP_OFF`), 329 (`G_FEE_DEST`), 487 (`rd_u32`), 530 (`tree_cap`), 550 (`may_open`), 553 (`refund_open`), 844-865 (`zero32`, `FeeRoute`, `fee_route`) and 1417-1419 (`fee_wallet_ok`); Aeneas now runs with `-split-files`, and `extract/lean/PoolPure/FunsExternal.lean` (hand-written, trusted) defines the two core functions Aeneas has no model of: `u64::from_ne_bytes` as `from_le_bytes` (SBF is little-endian) and `Option::eq`. One hand-written Rust line: the `pool_stmt::notetree::TREE_CAPACITY = 1 << 20` stand-in (stmt/src/notetree.rs:23).

| Model / guard | Theorem (extract/lean/PoolPureProofs.lean) | Status |
|---|---|---|
| `mayOpen t` (op 65) | `may_open_spec`, `may_open_model` | **[machine]** |
| `refundOpen` body (op 56) | `refund_open_spec`, `refund_open_model` (also `next = u32::MAX` reads false) | **[machine]** |
| tree capacity never 0 | `tree_cap_spec`, `tree_capacity_val` (a stored 0 reads as 2^20) | **[machine]** |
| `onCurve ∧ plain` at op 66 | `fee_wallet_ok_spec`, `fee_wallet_ok_needs_all` (the curve probe's answer is the last conjunct) | **[machine]** |
| `feeSink` route (ops 41/55) | `fee_route_spec`: Wallet iff the passed account is the configured one, writable, and the probe says it can take; Float with none set, or when the probe says it cannot | **[machine]**, given `zero32 dest = ok z` |
| `zero32` = all 32 bytes zero | not proved (extracted; tested by `zero32_pins` :2978) | hand |
| `wallet_cannot_take` :881-885 | not extracted (reads `AccountView`) | hand |

