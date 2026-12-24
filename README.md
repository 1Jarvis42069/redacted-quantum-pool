# Redacted Quantum Pool

A privacy pool for SOL on Solana. The proofs and the notes rest only on hashes (a STARK over Poseidon2, built with
Plonky3), with no elliptic-curve assumption a quantum computer could break; Solana transaction signatures (deposits,
fee payers, the members of the multisig that holds the upgrade authority) are still classical Ed25519. You make SOL private in fixed pieces and later make it
public to any address. An exit can be linked only to the set of earlier deposits of the same piece size; while few
people use the pool that set is small, so waiting for more deposits gives more privacy.

| Folder | What it is |
|---|---|
| `pool/` | The on-chain pool program and its proof verifier (`pool/pool/program`), the statement (`pool/pool/stmt`), test harnesses and the build scripts (`pool/scripts`). |
| `prover/` | The prover, built to WebAssembly so it runs in your browser or on your machine. |
| `lean/` | Lean 4 proofs about the pool's rules, checked against an extracted snapshot of the Rust code. |

The SDK, the command line and the relayer that use this pool are in `toolkit/` of
**https://github.com/1Jarvis42069/redacted-quantum-vault**.

> **Not externally audited.** It has had many internal adversarial review rounds and the Lean proofs listed in
> `lean/README.md`, not an outside audit. The program is live on mainnet and can be upgraded, with no time lock, by a
> 3-of-5 multisig: the Redacted quantum vault (same authority as the vault program), not by any one key. Keep amounts
> small until the code has survived public review and time.

| | |
|---|---|
| Program id | `2v5Bpm3wuVuFfUSvxPykxEY2mWLbVmMwryaVy6JkRLYg` |
| This build on mainnet since | slot 483745466 (2026-12-20 UTC) |
| Mainnet build | `pool/scripts/build-prod.sh mainnet-beta`: 421,400 bytes, sha256 `63ac3ed84e38e967895b5066de66f5dc3536159af2ba3762ed22b0a18af90328` |

Who can upgrade it, with no wallet or key file: read the upgrade authority, then check it is off the ed25519 curve.
An off-curve address has no private key, so no single person can sign for it: only the vault program that derives
it can, acting on a proposal its members approved (3 of 5).

```sh
R=https://api.mainnet-beta.solana.com
PD=$(curl -s $R -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getAccountInfo","params":["2v5Bpm3wuVuFfUSvxPykxEY2mWLbVmMwryaVy6JkRLYg",{"encoding":"jsonParsed"}]}' | jq -r .result.value.data.parsed.info.programData)
AUTH=$(curl -s $R -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getAccountInfo","params":["'$PD'",{"encoding":"jsonParsed"}]}' | jq -r .result.value.data.parsed.info.authority); echo $AUTH
node -e 'const {PublicKey}=require("@solana/web3.js"); console.log("has a private key:", PublicKey.isOnCurve(new PublicKey(process.argv[1]).toBytes()))' $AUTH   # must print false
```

## Official places

- The only official website is **https://redacted-usd.xyz**.
- The only official source is the `main` branch of **https://github.com/1Jarvis42069/redacted-quantum-pool**.

## Nothing hosted that you need

You can make SOL private and public with the SDK and your own RPC. The relayer that pays the network fee for a
private exit is optional, and its code is public so anyone can run one.

## Check that mainnet runs this source

The build needs an Apple-silicon Mac (the script uses the macOS `llvm-strip`), platform-tools v1.58 at
`~/.cache/solana/v1.58/platform-tools`, an unmodified Plonky3 v0.8.0 next to the program, and the crates already
fetched (it builds offline: run `cargo fetch` in `pool/program` once). The script refuses anything else. On one
machine the same source gives the same bytes in any directory; the script notes that the `CARGO_HOME` path is part of
what the compiler hashes, so another machine may need the same path. Reproduction on other machines has not been
tested yet.

```sh
cd pool
git clone https://github.com/Plonky3/Plonky3 third_party/Plonky3
git -C third_party/Plonky3 checkout a21e3ed42905040ad49c519e402f018381c12d0c
bash scripts/build-prod.sh mainnet-beta        # writes out/prod/verifier.so
shasum -a 256 out/prod/verifier.so
solana program dump -u mainnet-beta 2v5Bpm3wuVuFfUSvxPykxEY2mWLbVmMwryaVy6JkRLYg onchain.so
head -c 421400 onchain.so | shasum -a 256          # must print the same hash
tail -c +421401 onchain.so | tr -d '\000' | wc -c  # must print 0: nothing but zeros after the program
```

`scripts/check-repro.sh` builds twice from clean copies in two directories and compares the hashes.

The Mollusk test harness (`pool/pool/harness`) reads the mainnet feature list from the vault repository, so clone
`redacted-quantum-vault` next to this repository first.

## The prover

`prover/Cargo.toml` uses the same Plonky3 checkout. Before building it, change the one `[patch.'file:///...']` line
to the absolute path of `pool/third_party/Plonky3/maybe-rayon` in your checkout.

## The Lean proofs

`lean/README.md` lists what is proved. `lean/run.sh` rebuilds the model and the proofs, checks for `sorry` and
compares the axioms with the recorded lists. The extraction step also needs Charon and Aeneas and a Mathlib build,
which it expects in a sibling `lean-wots` folder; that toolchain is not part of this repository yet.

## License

MIT, see `LICENSE`. Plonky3 is fetched separately under its own license.
