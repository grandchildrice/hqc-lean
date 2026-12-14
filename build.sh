#!/usr/bin/env bash
# hqc-lean build helper — plain `lean -o` recipe (Lean 4.35.0).
#
# This is the same recipe the proofs were developed with: each file is compiled by a
# direct `lean -o <file>.olean <file>.lean` invocation against the pinned prebuilt
# Aeneas/Mathlib lake packages (no lake wrapper, no elaboration caching trickery).
#
# Two module groups live in this tree and are compiled with different search paths,
# because the two Aeneas extraction generations use overlapping module names:
#   RS group (Contract 3 chain) — module roots are HqcLean/ and HqcKem/:
#     HqcKem/HqcKem.lean (the RS-rooted extraction, module `HqcKem`) and the
#     HqcLean/*.lean layer files (modules `Layer1`, `Lfsr`, ... found via HqcLean/).
#   RM group (Contracts 1 and 2) — module root is the repository root:
#     HqcKem/{Types,TypesExternal,FunsExternal,Funs}.lean (modules `HqcKem.*`,
#     the reed-muller-rooted extraction) + HqcLean/Contract{1,2}.lean
#     (modules `HqcLean.Contract1`/`HqcLean.Contract2`).
# The two groups are never co-imported by any single file and must not be merged
# into one search path: module `HqcKem` (a file, the RS extraction) and the
# `HqcKem.*` module family (a directory, the RM extraction) collide.
#
# Usage:
#   ./build.sh <file>   compile one file, e.g. `./build.sh HqcLean/Asm.lean`
#   ./build.sh all      compile everything in dependency order
#   ./build.sh all-rs   RS group only (the Contract-3 chain + gate/verify files)
#   ./build.sh all-rm   RM group only (Contracts 1/2)
#
# Expected result per file: BUILD_EXIT=0. The only `declaration uses 'sorry'`
# warnings in the tree come from HqcKem/HqcKem.lean's five pristine, out-of-scope
# reed_solomon.{encode,syndromes,elp,error_values,decode} stubs (kept as a read-only
# oracle; they are NOT part of the reed_solomon_decode_wa call chain — see ROADMAP.md).
set -u
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
LEAN_BIN="${LEAN:-lean}"
PKGS="${HQC_LEAN_PKGS:-}"
if [ -z "$PKGS" ]; then
  echo "build.sh: HQC_LEAN_PKGS is not set." >&2
  echo "  Set it to a directory holding the prebuilt lake packages the Aeneas" >&2
  echo "  extraction needs (aeneas, mathlib, batteries, plausible, Qq, proofwidgets," >&2
  echo "  aesop, importGraph, Cli, LeanSearchClient) — i.e. a directory containing" >&2
  echo "  aeneas/backends/lean/.lake/build/lib/lean, mathlib/.lake/build/lib/lean, ..." >&2
  echo "  See README.md, section 'Prerequisites'." >&2
  exit 2
fi
if ! command -v "$LEAN_BIN" >/dev/null 2>&1; then
  echo "build.sh: 'lean' not found (need leanprover/lean4 v4.35.0 on PATH, or set LEAN=/path/to/lean)." >&2
  exit 2
fi
PKG_PATHS="$PKGS/aeneas/backends/lean/.lake/build/lib/lean:$PKGS/mathlib/.lake/build/lib/lean:$PKGS/batteries/.lake/build/lib/lean:$PKGS/plausible/.lake/build/lib/lean:$PKGS/Qq/.lake/build/lib/lean:$PKGS/proofwidgets/.lake/build/lib/lean:$PKGS/aesop/.lake/build/lib/lean:$PKGS/importGraph/.lake/build/lib/lean:$PKGS/Cli/.lake/build/lib/lean:$PKGS/LeanSearchClient/.lake/build/lib/lean"
RS_LEAN_PATH="$ROOT/HqcLean:$ROOT/HqcKem:$PKG_PATHS"
RM_LEAN_PATH="$ROOT:$PKG_PATHS"

RS_ORDER=(
  HqcKem/HqcKem.lean
  HqcLean/Layer1.lean
  HqcLean/Lfsr.lean
  HqcLean/SynBridge.lean
  HqcLean/CopyLoops.lean
  HqcLean/EncodeBridge.lean
  HqcLean/Asm.lean
  HqcLean/Contract3.lean
  HqcLean/BoolChecks.lean
  HqcLean/BoolChecks192_256.lean
  HqcLean/FinalVerify.lean
  HqcLean/ModelCheck10826.lean
  HqcLean/NegControl.lean
  HqcLean/ProbeLoop.lean
  HqcLean/ProbeLoops.lean
)
RM_ORDER=(
  HqcKem/TypesExternal.lean
  HqcKem/Types.lean
  HqcKem/FunsExternal.lean
  HqcKem/Funs.lean
  HqcLean/Contract1.lean
  HqcLean/Contract2.lean
)

# lean prints diagnostics on stdout; logs go OUTSIDE the source tree by default
# (build artifacts and logs are not part of the published repository).
LOGDIR="${HQC_LOG_DIR:-$(mktemp -d)}"
mkdir -p "$LOGDIR"

compile() {  # $1 = path relative to the repository root
  local rel="$1" out rc
  out="${rel%.lean}.olean"
  case "$rel" in
    HqcKem/Types.lean|HqcKem/TypesExternal.lean|HqcKem/Funs.lean|HqcKem/FunsExternal.lean|HqcLean/Contract1.lean|HqcLean/Contract2.lean)
      export LEAN_PATH="$RM_LEAN_PATH" ;;
    *)
      export LEAN_PATH="$RS_LEAN_PATH" ;;
  esac
  timeout 1800 "$LEAN_BIN" -o "$out" "$rel" >"$LOGDIR/$(basename "${rel%.lean}").log" 2>"${rel%.lean}_err.log"
  rc=$?
  echo "BUILD_EXIT=$rc $rel"
  if [ "$rc" -ne 0 ]; then
    echo "  diagnostics: $LOGDIR/$(basename "${rel%.lean}").log"
    FAILURES=$((FAILURES + 1))
  fi
}

FAILURES=0
case "${1:-}" in
  all-rs) for f in "${RS_ORDER[@]}"; do compile "$f"; done ;;
  all-rm) for f in "${RM_ORDER[@]}"; do compile "$f"; done ;;
  all)    for f in "${RS_ORDER[@]}" "${RM_ORDER[@]}"; do compile "$f"; done ;;
  "")
    echo "build.sh: give a file (e.g. HqcLean/Asm.lean) or 'all' / 'all-rs' / 'all-rm'. Run from the tree root." >&2
    exit 2 ;;
  *) compile "$1" ;;
esac
if [ "$FAILURES" -ne 0 ]; then
  echo "build.sh: $FAILURES file(s) FAILED"
  exit 1
fi
exit 0
