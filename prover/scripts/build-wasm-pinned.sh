#!/bin/bash
# Reproducible browser-prover wasm, independent of where the prover and pool trees are checked out.
# Why: the wasm embeds absolute source paths (panic locations) and cargo hashes path dependencies' absolute paths,
# so the same commits built at two paths gave two shas. This builds HEAD of the prover and the sibling pool repo at ONE
# fixed path (/tmp/pool-prover-build, git worktrees, fixed target dir, cargo home remapped) and copies the wasm out.
# The site's apps/web/public/prover/pool-prover.wasm is made with this script (its sha is CREDIT_PROVER_SHA256).
# Usage: scripts/build-wasm-pinned.sh <localnet|devnet|mainnet-beta> <program_id_hex64> <out.wasm>
set -euo pipefail
CLUSTER=${1:?usage: build-wasm-pinned.sh <cluster> <program_id_hex64> <out.wasm>}; PID=${2:?program id}; OUT=${3:?out file}
case "$CLUSTER" in localnet|devnet|mainnet-beta) ;; *) echo "build-wasm-pinned: unknown cluster $CLUSTER" >&2; exit 2;; esac
PROVER="$(cd "$(dirname "$0")/.." && pwd -P)"
POOL="$(cd "$PROVER/../pool" && pwd -P)"
P3="$(cd "$POOL/third_party" && pwd -P)"
CH="$(cd "${CARGO_HOME:-$HOME/.cargo}" && pwd -P)"
[ -z "${RUSTFLAGS:-}" ] || { echo "build-wasm-pinned: RUSTFLAGS is set; refusing" >&2; exit 2; }
for r in "$PROVER" "$POOL" "$P3/Plonky3"; do
  [ -z "$(git -C "$r" status --porcelain --untracked-files=no)" ] || { echo "build-wasm-pinned: $r has uncommitted changes" >&2; exit 2; }
done
STAGE=/tmp/pool-prover-build                               # fixed: the sha depends on this path
LOCK=$STAGE.lock
mkdir "$LOCK" 2>/dev/null || { echo "build-wasm-pinned: $LOCK exists (another build, or a stale lock)" >&2; exit 2; }
cleanup() {
  git -C "$PROVER" worktree remove --force "$STAGE/prover" >/dev/null 2>&1 || true
  git -C "$POOL" worktree remove --force "$STAGE/pool" >/dev/null 2>&1 || true
  git -C "$PROVER" worktree prune; git -C "$POOL" worktree prune
  rm -rf "$STAGE" "$LOCK"
}
trap cleanup EXIT
rm -rf "$STAGE"; mkdir -p "$STAGE"
STAGE="$(cd "$STAGE" && pwd -P)"                             # cargo sees the physical path (/private/tmp on macOS)
git -C "$PROVER" worktree prune; git -C "$POOL" worktree prune
git -C "$PROVER" worktree add --detach "$STAGE/prover" HEAD >/dev/null
git -C "$POOL" worktree add --detach "$STAGE/pool" HEAD >/dev/null
ln -s "$P3" "$STAGE/pool/third_party"
cd "$STAGE/prover"
# The manifest's [patch] names the canonical freeze2 path; give cargo the same patch for the fixed path.
env -u CARGO_TARGET_DIR CARGO_TARGET_DIR="$STAGE/target" RUSTFLAGS="--remap-path-prefix=$CH=/cargo" \
  POOL_CLUSTER="$CLUSTER" POOL_PROGRAM_ID="$PID" \
  cargo build --lib --release --target wasm32-unknown-unknown --features "cluster-$CLUSTER" --offline \
  --config "patch.'file://$STAGE/pool/third_party/Plonky3/maybe-rayon'.p3-maybe-rayon.path='$STAGE/prover/vendor/p3-maybe-rayon'"
cp "$STAGE/target/wasm32-unknown-unknown/release/pool_browser_prover.wasm" "$OUT"
echo "wasm sha256 $(shasum -a 256 "$OUT" | cut -d' ' -f1) ($CLUSTER, program $PID, prover $(git -C "$PROVER" rev-parse --short HEAD), pool $(git -C "$POOL" rev-parse --short HEAD))"
