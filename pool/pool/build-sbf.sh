#!/bin/bash
# Proposal-only sBPF build. Remove generated throwaway keypairs unread on success or failure.
set -euo pipefail
cd "$(dirname "$0")/program"
trap 'find target/deploy -name "*-keypair.json" -type f -delete 2>/dev/null || true' EXIT
rm -f target/deploy/pool_verifier.so
# Use the already installed tools directly; rustup's global +solana link is outside this workspace.
TOOLS=$HOME/.cache/solana/v1.58/platform-tools
export PATH="$TOOLS/rust/bin:$PATH"
export RUSTC="$TOOLS/rust/bin/rustc"
FEAT="$1${2:+,$2}"
CLUSTER_N=0
CHOSEN=""
IFS=',' read -ra PARTS <<< "$FEAT"
for p in "${PARTS[@]}"; do
  case "$p" in
    cluster-localnet|cluster-devnet|cluster-mainnet-beta)
      CLUSTER_N=$((CLUSTER_N + 1))
      CHOSEN="$p"
      ;;
  esac
done
if [ "$CLUSTER_N" -gt 1 ]; then
  echo "build-sbf: exactly one cluster-* feature" >&2
  exit 1
fi
if [ "$CLUSTER_N" -eq 0 ]; then
  FEAT="${FEAT:+$FEAT,}cluster-localnet"
  CHOSEN="cluster-localnet"
fi
case "$CHOSEN" in
  cluster-localnet) GENESIS="11111111111111111111111111111111"; DEPLOY_ID="BgBhcaacS7vo3JXBvCYAyJwXa6EoR3UZHUJgD45f3dxh" ;;
  cluster-devnet) GENESIS="EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"; DEPLOY_ID="9wbM1GeY7ZB1ixBPLKJ2EjBRgBcX2NHQxxQkY4Eh2Xy6" ;;
  cluster-mainnet-beta) GENESIS="5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"; DEPLOY_ID="2v5Bpm3wuVuFfUSvxPykxEY2mWLbVmMwryaVy6JkRLYg" ;;
esac
# deploy_id: the id this cluster's ELF compiles in (V7 7.6); stmt_program_id: pool_stmt::POOL_PROGRAM_ID ([0x9e; 32]).
echo "cluster=${CHOSEN} genesis=${GENESIS} deploy_id=${DEPLOY_ID} stmt_program_id=BgBhcaacS7vo3JXBvCYAyJwXa6EoR3UZHUJgD45f3dxh features=${FEAT}"
cargo-build-sbf \
  --arch v3 --tools-version v1.58 --skip-tools-install --no-rustup-override --offline --features "$FEAT"
test -f target/deploy/pool_verifier.so
mkdir -p ../../out/so
cp target/deploy/pool_verifier.so "../../out/so/verifier_$1${2:+_$2}.so"
echo "built ../../out/so/verifier_$1${2:+_$2}.so"
