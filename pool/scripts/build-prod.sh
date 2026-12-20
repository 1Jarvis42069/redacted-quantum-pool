#!/bin/bash
# Production sBPF build of the pool program (T128 salt10 / FRI 3+7 / sparse / streaming).
# Omits lab-only features: profile, labheap, monolith (ops 0, 1, 2, 3).
# Does not generate a deploy keypair.
#
# Profile `release` is opt-level "z" with fat LTO. p3-field, p3-monty-31, and
# pool-stmt are overridden to opt-level 2 in pool/program/Cargo.toml. Do not
# change those levels here. `--size` selects profile `release-size` (also
# opt-level "z") only after CU is remeasured on the resulting ELF.
#
# The cluster argument is required. pool-stmt refuses to compile unless exactly
# one of cluster-localnet, cluster-devnet, cluster-mainnet-beta is enabled.
# Usage: build-prod.sh <localnet|devnet|mainnet-beta> [--size]
#
# Reproducible: the same source gives the same ELF sha in any directory.
# pool/stmt, pool/vendor and third_party are path deps outside the program's
# workspace, so cargo hashes their absolute paths into -C metadata (symbol hashes,
# hence LTO code order) and rustc puts them into panic-location strings. So cargo
# always builds through one fixed symlink, $FIXED -> this repo (cargo keeps the
# path lexical), under a lock; $FIXED is remapped to /pool and CARGO_HOME to
# /cargo. Two clean copies on one machine give one sha; another machine also
# needs the same CARGO_HOME path (RUSTFLAGS text). The toolchain (platform-tools
# v1.58: anza rustc 1e20dd0d5, cargo bbbd3a7) and Plonky3 (v0.8.0 a21e3ed, clean)
# are pinned below; the build refuses anything else. scripts/check-repro.sh builds
# twice from clean copies in two directories and compares the shas.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
FIXED=/tmp/redacted-pool-build-src
TOOLS="$HOME/.cache/solana/v1.58/platform-tools"
PIN_RUSTC=1e20dd0d58d5fc0fda2a882f3638a337d51df93e
PIN_CARGO=bbbd3a76017677319ff85d096a7c9bee9813c3db
PIN_PLONKY3=a21e3ed42905040ad49c519e402f018381c12d0c
RUSTC_VV="$("$TOOLS/rust/bin/rustc" -vV)"
grep -q "^$PIN_RUSTC " "$TOOLS/version.md" && grep -q "^$PIN_CARGO " "$TOOLS/version.md" \
  && grep -qx "commit-hash: $PIN_RUSTC" <<< "$RUSTC_VV" \
  || { echo "build-prod: platform-tools at $TOOLS is not the pinned v1.58 (rustc $PIN_RUSTC)" >&2; exit 1; }
P3="$ROOT/third_party/Plonky3"
[ "$(git -C "$P3" rev-parse HEAD)" = "$PIN_PLONKY3" ] && [ -z "$(git -C "$P3" status --porcelain)" ] \
  || { echo "build-prod: $P3 is not a clean Plonky3 $PIN_PLONKY3" >&2; exit 1; }
CARGO_HOME_DIR="$(cd "${CARGO_HOME:-$HOME/.cargo}" && pwd -P)"
export PATH="$TOOLS/rust/bin:$PATH"
export RUSTC="$TOOLS/rust/bin/rustc"
export RUSTFLAGS="${RUSTFLAGS:--C link-arg=-z -C link-arg=notext -C link-arg=--icf=all} --remap-path-prefix=$FIXED=/pool --remap-path-prefix=$CARGO_HOME_DIR=/cargo"
PROFILE=release
OUT_REL=release
CLUSTER=""
for arg in "$@"; do
  case "$arg" in
    --size)
      PROFILE=release-size
      OUT_REL=release-size
      ;;
    localnet|devnet|mainnet-beta)
      if [ -n "$CLUSTER" ]; then
        echo "build-prod: exactly one cluster argument" >&2
        exit 1
      fi
      CLUSTER="$arg"
      ;;
    *)
      echo "usage: build-prod.sh <localnet|devnet|mainnet-beta> [--size]" >&2
      exit 1
      ;;
  esac
done
if [ -z "$CLUSTER" ]; then
  echo "usage: build-prod.sh <localnet|devnet|mainnet-beta> [--size]" >&2
  echo "refusing to build: pool-stmt has no default cluster" >&2
  exit 1
fi
case "$CLUSTER" in
  localnet) GENESIS="11111111111111111111111111111111"; DEPLOY_ID="BgBhcaacS7vo3JXBvCYAyJwXa6EoR3UZHUJgD45f3dxh" ;;
  devnet) GENESIS="EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"; DEPLOY_ID="9wbM1GeY7ZB1ixBPLKJ2EjBRgBcX2NHQxxQkY4Eh2Xy6" ;;
  mainnet-beta) GENESIS="5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d"; DEPLOY_ID="2v5Bpm3wuVuFfUSvxPykxEY2mWLbVmMwryaVy6JkRLYg" ;;
esac
# Build-time POOL_PROGRAM_ID in pool/stmt ([0x9e; 32]), not a deployed address.
PROGRAM_ID="BgBhcaacS7vo3JXBvCYAyJwXa6EoR3UZHUJgD45f3dxh"
# V7 7.6: DEPLOY_ID is the program id this cluster's ELF compiles in (lifecycle.rs *_PDAS); it runs at no other address
# (Custom 202). scripts/check-deploy-target.sh checks a deploy target against it.
FEATURES="t128,salt10,fri37,sparse,querylab,cluster-${CLUSTER}"
# r29 I-3: a production ELF never carries the rehearsal (small tree capacity) feature, whatever the caller exports.
case ",${FEATURES},${CARGO_FEATURES:-},${POOL_FEATURES:-},${RUSTFLAGS:-}," in
  *rehearsal*) echo "build-prod: refusing the rehearsal feature in a production build" >&2; exit 1 ;;
esac
echo "cluster=${CLUSTER} genesis=${GENESIS} deploy_id=${DEPLOY_ID} stmt_program_id=${PROGRAM_ID} features=${FEATURES} profile=${PROFILE}"
for _ in $(seq 1 3600); do mkdir "$FIXED.lock" 2>/dev/null && break; sleep 1; done
[ -d "$FIXED.lock" ] || { echo "build-prod: $FIXED.lock is held" >&2; exit 1; }
trap 'rm -f "$FIXED"; rmdir "$FIXED.lock"' EXIT
ln -sfn "$ROOT" "$FIXED"
cargo build --manifest-path "$FIXED/pool/program/Cargo.toml" --profile "$PROFILE" --offline --target sbpfv3-solana-solana --features "$FEATURES"
cd "$ROOT/pool/program"
mkdir -p ../../out/prod
cp "target/sbpfv3-solana-solana/${OUT_REL}/pool_verifier.so" ../../out/prod/verifier.unstripped.so
# Keep the global `entrypoint` symbol; drop the rest of .symtab / .strtab.
# A fully symbol-free ELF had identical .text/.rodata but exhausted the 1.4M CU
# cap on setup-0 in Mollusk. Deploy the kept-entrypoint file.
STRIP="$TOOLS/rust/lib/rustlib/aarch64-apple-darwin/bin/llvm-strip"
cp ../../out/prod/verifier.unstripped.so ../../out/prod/verifier.so
"$STRIP" --strip-all --keep-symbol=entrypoint ../../out/prod/verifier.so
wc -c ../../out/prod/verifier.unstripped.so ../../out/prod/verifier.so
shasum -a 256 ../../out/prod/verifier.so
