#!/usr/bin/env bash
# lean-pool: rebuild the model and the proofs, check that no sorry is present, and compare the axioms with the
# recorded lists. It makes no network calls; it needs the
# toolchains and the Mathlib build that ../lean-wots/run.sh already installed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
WOTS="$ROOT/../lean-wots"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
gate() { "$@"; }
say() { printf '\n== %s\n' "$*"; }

say "snapshot"
[ "$(cat "$ROOT/rust-snapshot/SOURCE_COMMIT")" = 66e718807fcf5faf86b6db083330f6ee04c98cb9 ]
[ "$(shasum -a 256 "$ROOT/rust-snapshot/pool/program/src/lifecycle.rs" | cut -d' ' -f1)" = 256897878dcd064989575bf07150112940ef33e92813e43e34a6887e0e3815e8 ]

say "no sorry / admit / axiom / unsafe in hand-written Lean"
if grep -nE '\b(sorry|admit|axiom|unsafe|implemented_by|extern)\b' "$ROOT"/lean/LeanPool/*.lean "$ROOT"/lean/*.lean "$ROOT"/extract/lean/PoolPureProofs.lean "$ROOT"/extract/lean/PoolPure/FunsExternal.lean; then
  echo "forbidden construct found" >&2; exit 1; fi

say "model (core Lean only)"
cd "$ROOT/lean"
gate lake build 2>&1 | tail -3
gate lake env lean Axioms.lean > "$ROOT/axioms.new" 2>&1
grep -v '\[lean\]' "$ROOT/axioms.new" | diff - "$ROOT/axioms.txt"; rm "$ROOT/axioms.new"

say "extraction: crate from snapshot lines, Charon, Aeneas, compare with the checked-in output"
cd "$ROOT/extract"
./make-crate.sh
( cd pure && CARGO_NET_OFFLINE=true gate "$WOTS/tools/aeneas/charon" cargo --preset=aeneas --dest-file ../pool_pure.llbc >/dev/null 2>&1 )
TMP="$(mktemp -d)"
gate "$WOTS/tools/aeneas/aeneas" -backend lean -dest "$TMP" -subdir PoolPure -split-files -no-progress-bar pool_pure.llbc >/dev/null
for f in Types Funs FunsExternal_Template; do diff "$TMP/PoolPure/$f.lean" "lean/PoolPure/$f.lean"; done; rm -rf "$TMP"

say "helper proofs (Aeneas backend + Mathlib from lean-wots)"
cd "$ROOT/extract/lean"
[ -e .lake/packages ] || { mkdir -p .lake; ln -s "$WOTS/lean/.lake/packages" .lake/packages; }
gate lake build 2>&1 | tail -3
gate lake env lean Axioms.lean 2>&1 | grep -v '\[lean\]' | diff - "$ROOT/extract/axioms.txt"

say "PASS"
