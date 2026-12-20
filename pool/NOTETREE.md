# On-Chain Note Tree Design (`NOTETREE.md`)

**Repo:** `<workdir>/reviewer-float/work`  
**Date:** 2026-11-27  
**Status:** Design + sBPF CU measurements complete; ready for implementation.

---

## 1. Hash Function & Circuit Compatibility

The on-chain note tree is an append-only incremental binary Merkle tree of note commitments, hashed **identically** to `NarrowAir`'s membership check (`pool/stmt/src/narrow.rs`, blocks `6..26`):

- **Field:** KoalaBear, prime $p = 2^{31} - 2^{24} + 1 = 2{,}130{,}706{,}433 = \text{0x7f000001}$.
- **Digest:** $D = 9$ canonical KoalaBear elements (`36` bytes, `9 x u32 LE`, every limb strictly $< p$).
- **Permutation:** Poseidon2 width $W = 24$, S-box $x^3$, $R_F = 12$ ($6$ begin + $6$ end), $R_P = 46$, HorizenLabs Grain-LFSR round constants (`KB_BEGIN`, `KB_PART`, `KB_END` in `pool/stmt/src/constants.rs`), pre-converted to KoalaBear Montgomery form at compile time.
- **Linear layers:** `GenericPoseidon2LinearLayersKoalaBear` (`MDSMat4` + outer circulant for external rounds; sparse shift/add diagonal `V` for internal rounds). Round 0 applies `external_linear_layer` before adding `KB_BEGIN[0]`, matching `NarrowAir::rounds`.
- **Merkle node compression at `level in 0..20`:**
  $$\text{state} = [\underbrace{\text{left}}_{9},\; \underbrace{\text{right}}_{9},\; 16 + \text{level},\; 0,\; 0,\; 0,\; 0,\; 0]$$
  $$\text{node}(\text{level}, \text{left}, \text{right}) = \text{permute\_kb24}(\text{state})[0..9]$$
- **Leaf commitment (computed off-chain by prover/client, validated on-chain for canonical limbs):**
  - `ak = H_1(sk, 0)`, `t = H_3(nk, r)`, `pre = H_4(ak, t)`, `C = H_5(pre, [v_0..v_3, 0..0])`.
  - Both `C_in` and `C_out` share domain tag `5`, so deposited notes, change notes (`pub_sign = 0`), top-up outputs (`pub_sign = 1`), and private-transfer outputs (`pub_sign = 0, pub_amount = 0`) are all first-class spendable commitments in the same tree.
- **Zero-subtree table (`ZERO[0..=20]`):**
  - `ZERO[0] = [0u32; 9]`
  - `ZERO[lvl + 1] = node(lvl, ZERO[lvl], ZERO[lvl])`
  - `EMPTY_ROOT = ZERO[20]` = `[161128268, 1471288321, 635774934, 362968931, 338092530, 705258175, 1205794646, 256721004, 145002421]`
  - Precomputed as `const ZERO_HASHES_M` in `.rodata` (`756 B`), verified by unit test against `NarrowAir::node`.
- **Circuit changes:** **None.** The STARK AIR (`NarrowAir`) is untouched.

---

## 2. Tree Depth, Capacity & Root-History Ring

- **Depth:** `TREE_DEPTH = 20` (matches `air::DEPTH = 20`).
- **Capacity:** $2^{20} = 1{,}048{,}576$ notes. Attempting to append when `next_index >= 2^20` is rejected with `G_TREE_FULL` (`Custom(163)`).
- **Frontier:** 20 filled left-subtree digests (`20 * 36 = 720 B`). Appending at `next_index` walks `lvl = 0..20`:
  - If bit `lvl` of `next_index` is `0`: save `frontier[lvl] = cur`, compute `cur = node(lvl, cur, ZERO[lvl])`.
  - If bit `lvl` of `next_index` is `1`: compute `cur = node(lvl, frontier[lvl], cur)`.
- **Root-history ring:** `ROOT_RING_LEN = 256` slots (`256 * 36 = 9,216 B`).
  - At initialization (`next_index = 0`), slot `0` holds `EMPTY_ROOT`, `ring_head = 0`, `root_count = 1`.
  - Each append (deposit, exit change `c_out`, top-up output `c_out`, private-transfer output `c_out`) advances `ring_head = (ring_head + 1) % 256`, writes `new_root` at `ring_head`, and increments `next_index` and `root_count`.
  - **Pre-proving window:** With ~43 s browser T192 proving time, 256 roots tolerates up to **256 concurrent deposits/spends** during proof generation (~6 notes/s sustained) without invalidating an in-flight proof.
  - **Root membership check (`finalize` op 40 and `payout` op 41):** Scans backwards from `ring_head` for `min(root_count, ring_len)` entries:
    - Most recent root hits on iteration `0` (~15 CU).
    - Unwritten zero slots (when `root_count < 256`) are never scanned, preventing a zero-root forgery.
    - Worst-case scan (256 entries, stale root) takes ~3,000 CU and rejects with `G_UNKNOWN_ROOT` (`Custom(164)`).

---

## 3. Measured On-Chain sBPF CU (Mollusk, 253 Mainnet Features)

Measured directly on compiled sBPF v3 (`pool/program`, `p3-monty-31` + `pool-stmt` at `opt-level = 2`, `overflow-checks = true`):

| Operation | Implementation | Measured sBPF CU | Headroom vs 1.4M CU |
|---|---|---:|---:|
| 1 Poseidon2 width-24 perm (`permute_kb24`) | `GenericPoseidon2LinearLayersKoalaBear` + pre-Montgomery constants | **64,772** `[measured]` | — |
| 1 Poseidon2 width-24 perm (alt) | Naive `s[i] * DIAG[i]` Montgomery mul | 84,004 `[measured]` | *(rejected: 20 perms > 1.4M)* |
| Full depth-20 insert (`frontier_append`, `idx = 0`) | 20 perms + frontier update | **1,292,171** `[measured]` | **107,829 CU** `[derived]` |
| Full depth-20 insert (`frontier_append`, `idx = 2^20 - 1`) | 20 perms + frontier read | **1,290,360** `[measured]` | **109,640 CU** `[derived]` |

**Conclusion:** A full depth-20 Poseidon2 KoalaBear width-24 insert fits in a **single atomic 1.4M CU Solana transaction** with **~108k CU headroom**:
- **`deposit` (op 53):** System transfer + `value_cap` check + `frontier_append` + ring push ≈ **~1.30M CU** (`< 1.40M`).
- **`payout` (op 41):** Root-ring check + SOL transfer + `frontier_append(c_out)` + ring push ≈ **~1.32M CU** (`< 1.40M`).
- **No split insert is required.** Atomic single-tx insert eliminates pending-queue griefing, stalled-insert DoS, and extra client round-trips, while keeping the STARK circuit hash 100% unchanged.

---

## 4. Account Layouts, Sizes & Rent (`6,960` lamports/byte)

All long-lived PDAs carry `version: u8 = 1` at byte `0` and zeroed reserved space for forward-compatible upgrades.

### `NoteTree` PDA (`[b"notetree-r4"]`, `10,240 B` = exact `MAX_PERMITTED_DATA_INCREASE`)

| Offset | Size (B) | Field | Description |
|---|---:|---|---|
| `0` | 1 | `version: u8` | Layout version (`= 1`) |
| `1` | 1 | `depth: u8` | Tree depth (`= 20`) |
| `2..4` | 2 | `ring_len: u16 LE` | Root-history ring capacity (`= 256`) |
| `4..8` | 4 | `next_index: u32 LE` | Next leaf index (`0..=2^20`); canonical crowd counter |
| `8..12` | 4 | `ring_head: u32 LE` | Most recent root slot (`0..ring_len`) |
| `12..16` | 4 | `root_count: u32 LE` | Total roots pushed (`>= 1`; `1` at init for `EMPTY_ROOT`) |
| `16..20` | 4 | `pending_deposits: u32 LE` | Step-1 deposits not yet appended |
| `20..64` | 44 | `reserved_head` | Zeroed reserved space for future header fields |
| `64..784` | 720 | `frontier` | 20 × 36 B filled left-subtree digests (`level 0..19`) |
| `784..10000` | 9,216 | `root_ring` | 256 × 36 B circular root-history buffer |
| `10000` | 1 | `bucket_version: u8` | `0`. The counters are reserved and not incremented |
| `10001..10008` | 7 | reserved | Zeroed |
| `10008..10136` | 128 | `bucket_counts` | 16 × u64 LE. Reserved for amount-bucket deposit counts. Stays zero |
| `10136..10240` | 104 | `reserved_tail` | Zeroed |

### `Pool` PDA (`[b"pool-r4"]`, `96 B`, unchanged size)

| Offset | Size (B) | Field | Description |
|---|---:|---|---|
| `0` | 1 | `version: u8` | Layout version (`= 1`) |
| `1..4` | 3 | `reserved_head` | Zeroed |
| `4..40` | 36 | `current_root` | Mirror of `notetree.root_ring[ring_head]` for 1-account RPC reads |
| `40..48` | 8 | `max_pub_amount: u64 LE` | Per-tx public amount cap (legacy `denom` slot, e.g. `value_cap`) |
| `48..84` | 36 | `last_commitment` | Most recently appended commitment (deposit or `c_out`) |
| `84..92` | 8 | `note_count: u64 LE` | Mirror of `notetree.next_index as u64` (privacy crowd counter) |
| `92..96` | 4 | `reserved_tail` | Zeroed |

### Rent Summary at Mainnet `6,960` lamports/byte (+ 128 B account header)

| Account | Data (B) | Rent-Exempt Minimum (lamports) | Rent (SOL) |
|---|---:|---:|---:|
| `Config` PDA (`config-r4`) | 128 | `1,781,760` `[derived]` | `0.001782` |
| `Float` PDA (`float-r4`) | 64 | `1,336,320` `[derived]` | `0.001336` |
| `Pool` PDA (`pool-r4`) | 96 | `1,559,040` `[derived]` | `0.001559` |
| `NoteTree` PDA (`notetree-r4`) | 10,240 | `72,161,280` `[derived]` | `0.072161` |
| **Total permanent state** | **10,528** | **`76,838,400`** `[derived]` | **`0.076838`** |

Because `NOTETREE_BYTES = 10,240 B` equals Solana's single-instruction `MAX_PERMITTED_DATA_INCREASE`, both `Pool` (`96 B`) and `NoteTree` (`10,240 B`) are initialized in **one** transaction (`op 54: init_pool_and_tree`) using Rule A (`Transfer` shortfall + `Allocate` + `Assign`).

---

## 5. Write-Lock Contention Analysis

- **Zero contention during STARK verification (49 of 52 withdrawal txs):** `create`, `upload`, `setup-0..7`, and `query-0..41` only write-lock the payer's own session PDAs (`[b"r4", payer, digest, role]`). They never touch `Pool` or `NoteTree`.
- **Read-only during `attach` (op 39) and `finalize` (op 40):** `finalize` reads `NoteTree` to verify root-ring membership (read-only lock), so it does not block other readers.
- **Write-lock only on `deposit` (op 53) and `payout` (op 41):** Both write-lock `(Pool, NoteTree)` for ~1.30M–1.32M CU.
  - Solana's per-writable-account block limit is `12,000,000` CU per 400 ms slot.
  - Throughput ceiling on a single tree: $\lfloor 12{,}000{,}000 / 1{,}320{,}000 \rfloor = \mathbf{9}$ inserts/slot $\approx \mathbf{22.5}$ **inserts/second** (`~1.94M` inserts/day, nearly 2× the tree's 1.05M capacity per day).
  - Under burst contention, Solana's banking stage serializes competing deposits/payouts across consecutive slots; clients use standard priority fees and retry on blockhash expiry.
  - **Future scaling path (if >20 inserts/s is ever needed):** Because `NoteTree` is versioned (`version = 1`) and isolated in its own PDA, a future V2 upgrade can introduce a small ring-buffer deposit queue or batched STARK tree-update rollup without changing user note commitments.

---

## 6. Instructions & New Guards

- **Op 54 (`init_pool_and_tree`):** One-time Rule A creation of `Pool` (96 B) and `NoteTree` (10,240 B). Seeds `root_ring[0] = EMPTY_ROOT`, `root_count = 1`, `pool[4..40] = EMPTY_ROOT`, `pool[40..48] = max_pub_amount`.
- **Op 53 (`deposit`):**
  - Accounts: `[payer (signer, writable), pool (writable), notetree (writable), config (readonly), System]`.
  - Data: `53 || amount (u64 LE) || commitment (36 B)`.
  - Enforces: `amount > 0`, canonical commitment (`9 x u32 < p`), `pool.lamports() + amount <= config.value_cap + rent_min(POOL_BYTES)`, `next_index < 2^20`.
  - Transfers `amount` SOL `payer -> pool`, appends `commitment` to `NoteTree`, pushes new root to `root_ring`, mirrors `new_root` and `next_index` to `Pool`.
- **Op 40 (`finalize`) & Op 41 (`payout`):**
  - Take `notetree` (`a[12]`) and `config` (`a[13]`).
  - Check proof `root` against `NoteTree`'s 256-root ring (`G_UNKNOWN_ROOT = Custom(164)`).
  - On `payout` (`nullifier[0] == 1`):
    - If `pub_sign == 1 && pub_amount > 0` (top-up): enforce `G_VALUE_CAP` (`pool.lamports() + pub_amount <= config.value_cap + rent_min(POOL_BYTES)`), transfer `payer -> pool`.
    - If `pub_sign == 0 && pub_amount > 0` (exit): enforce `pool_after >= rent_min(POOL_BYTES)`, transfer `pool -> recipient`.
    - If `pub_sign == 0 && pub_amount == 0` (private transfer): no SOL transfer.
    - Unconditionally append `c_out` to `NoteTree`, push new root to `root_ring`, mirror `new_root` / `c_out` / `next_index` to `Pool`, set `nullifier[0] = 2`.
- **New Guard IDs (`Custom(100 + id)`):**
  - `160` (`G_BAD_DEPOSIT`): bad data len, zero amount, non-signer, or non-canonical commitment limb (`>= p`).
  - `161` (`G_BAD_NOTETREE`): wrong PDA, owner, size, version, depth, or ring_len.
  - `162` (`G_VALUE_CAP`): deposit or top-up would exceed `config.value_cap + rent_min(POOL_BYTES)`.
  - `163` (`G_TREE_FULL`): `next_index >= 2^20`.
  - `164` (`G_UNKNOWN_ROOT`): proof root not present in the active `min(root_count, 256)` root-history ring.
