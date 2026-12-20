#!/bin/bash
# Reproducibility check for scripts/build-prod.sh: two clean builds of HEAD (git archive) in two
# directories with different path lengths, each with its own fresh target dir, must give the same
# stripped ELF sha. third_party is symlinked to this repo's Plonky3 checkout (build-prod.sh pins it).
# Usage: check-repro.sh <localnet|devnet|mainnet-beta>. Generates no keypair.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
CLUSTER="${1:?usage: check-repro.sh <localnet|devnet|mainnet-beta>}"
P3_PARENT="$(cd "$ROOT/third_party" && pwd -P)"
BASE="$(cd "$(mktemp -d)" && pwd -P)"
trap 'rm -rf "$BASE"' EXIT
SHAS=()
for d in a "copy-b-with-a-much-longer-directory-name"; do
  mkdir -p "$BASE/$d"
  git -C "$ROOT" archive HEAD | tar -x -C "$BASE/$d"
  ln -s "$P3_PARENT" "$BASE/$d/third_party"
  echo "build in $BASE/$d"
  "$BASE/$d/scripts/build-prod.sh" "$CLUSTER" > "$BASE/$d.log" 2>&1 || { tail -30 "$BASE/$d.log" >&2; exit 1; }
  SHA="$(shasum -a 256 "$BASE/$d/out/prod/verifier.so" | cut -d' ' -f1)"
  SHAS+=("$SHA")
  echo "  $SHA  $(wc -c < "$BASE/$d/out/prod/verifier.so" | tr -d ' ') bytes"
  if strings -n 6 "$BASE/$d/out/prod/verifier.so" | grep -q "$BASE\|$HOME"; then
    echo "check-repro: an absolute build path is still embedded" >&2; exit 1
  fi
done
echo "HEAD $(git -C "$ROOT" rev-parse HEAD) cluster=$CLUSTER"
if [ "${SHAS[0]}" = "${SHAS[1]}" ]; then echo "REPRODUCIBLE ${SHAS[0]}"; else echo "DIFFERENT ${SHAS[0]} ${SHAS[1]}" >&2; exit 1; fi
