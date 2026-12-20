# T128 streaming proposal: measured backend, unfinished session protocol

**No-go for launch.** The independent-query backend works in Mollusk, but expands the proof beyond K1. Setup initialization, setup computation transactions, uploads, close, payout, and agent integration are absent. `querylab` is a laboratory feature with a trusted setup fixture. No entrypoint authorizes a spend.

## Fixed parameter and wire contract

- KoalaBear^8, 2048 rows, 43 columns, blowup2^10, 28 queries, FRI log-arities [3,2], final128, ten-element salts, SHA-256 commitments/transcript.
- Compact envelope: 126,994 bytes (`u32 payload length | postcard proof | zero padding`). Maximum payload126,990. It preserves shared Merkle frontiers.
- Setup envelope: 12,800 bytes with the same framing. Maximum setup payload12,774: all 28 indices use four postcard bytes in the maximum. The fixed envelope prevents index-varint variation from affecting transport/account length.
- Each expanded query: 4,893 bytes. Three input-tree paths have depth22, and the two FRI paths depth19 and17. Opened rows, salts, field bytes and path lengths are fixed. No witness index is serialized.
- Reserving three instruction bytes per fragment leaves3,697 payload bytes. Setup uploads: 3×3,697 +1,709. Each query uploads3,697 +1,196. Planned instruction sizes are3,700/1,712 for setup and3,700/1,199 for queries.
- Thus actual expanded proof data is12,800 +28×4,893 =149,804 bytes (149,984 with60 fragment headers). **K1 fails.** A stateful shared-frontier cache or compact-account reader is needed before this format is a candidate.

## Implemented pieces

`pool/stmt/src/streaming.rs` reconstructs shared nodes off-chain, checks each reconstructed tree root, and expands all paths. The per-query verifier authenticates input rows, combines DEEP openings with the setup's alpha, folds through both FRI rounds, checks the final polynomial, and authenticates every reconstructed FRI row. It uses the pinned library's `open_inputs`, `fold_query` and MMCS routines.

Host preparation first verifies the complete proof with the ordinary verifier. The vendor `prepare_deferred_openings` hook replays the statement transcript and checks AIR constraints, while exporting opening claims/challenges. **Its successful return is partial verification, never spend authorization.** Query checks remain owed, and host preparation does not make an on-chain setup trusted.

The querylab session stores28 SHA-256 receipts (896 bytes), followed by the12,800-byte setup envelope. A reused4,893-byte buffer holds a query packet. Instruction `[20, q]` (q0..27) verifies that packet and atomically writes its receipt. Exact resends return without repeating verification; conflicting resends reject. A failed check leaves the receipt unchanged. The harness preinitializes the program-owned session; no initializer exists on-chain.

Mollusk enforces the real256 KB heap and1.4M CU per query. All28 queries,28 exact resends,28 conflicts,3 proof corruptions, owner/readonly/session-header/query-index controls have been exercised. See REPORT2.md and the final raw logs. The query-check instruction itself is only two bytes; upload transactions are not implemented and cannot be claimed as K4 passes.

## Setup design still owed (three computation transactions, separate from uploads)

The intended phases are:

1. Validate canonical statement/setup shape and version, pin its digest and commitments, replay the statement-bound transcript, and persist derived opening data.
2. Compute sparse periodic evaluations and the quotient/opening reductions, persisting checked intermediate values.
3. Check AIR constraints and the complete FRI transcript, derive every query index, then seal setup.

These boundaries are a proposal. They have **not** been fitted to1.4M CU or measured in Mollusk. Sparse preparation alone costs about1.84M CU, so merely wrapping each existing function in one transaction would fail. A further split within sparse preparation, an in-place reader, or precomputed evaluator structure must distribute work across the three budgets.

A real session must bind authority, nonce, parameter identifier, statement digest and setup digest; prevent setup changes after sealing; reject queries before seal; record each distinct query slot once; authorize finalization only after all28 slots pass; pay the recipient bound in the AIR; and close/refund the session exactly once. Upload fragments need index/length bounds and byte-identical resend rules. Atomicity must cover every error path. None of these lifecycle claims follows from the querylab fixture.

## Budget implications

A hypothetical fused schedule (verify on the second query fragment) is4 setup uploads +3 setup computations +56 query fragments +init/close =65 transactions:97.5s at1.5s,195s at3s. Fusion is unmeasured. Separate query checks add28 transactions, giving93:139.5/279s. No chain wall-clock claim is made.

The measured fixture's session and buffer imply about0.0957326 SOL refundable rent at the signed rate, before future lifecycle fields.65 signature fees plus a zero-data nullifier marker would cost0.00097524 SOL permanently; a32-byte nullifier account would cost0.0011378 SOL.93 transactions would exceed0.001 SOL even with the zero-data marker. Rent/close operations are not implemented.

## Agent/SDK/CLI/MCP proposal contract

Agents must select an explicit parameter/version identifier, prove locally with fresh OS entropy bound to the statement, retain the original fixed frame, and resend stored bytes. A changed root/recipient/mode/nullifier invalidates resume. Agents must wait for sealed setup, track all28 query slots, and distinguish uploaded bytes from verified queries. They must never infer verification from a host-prepared setup or the deferred-opening hook. Expose progress, refundable float, permanent fee estimate, and exact failure/retry status; never expose witness values, seeds, salts or RNG state in logs.

Only local proving/export and Mollusk query commands exist in this proposal. There is no functioning pool RPC client, SDK action, CLI withdrawal, MCP withdrawal tool, or payout integration. Real repositories remain unedited under the workspace rule.
