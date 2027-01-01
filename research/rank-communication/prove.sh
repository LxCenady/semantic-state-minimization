#!/usr/bin/env bash
# Build in a new directory using a compiled Mathlib tree. No network calls.
set -euo pipefail
: "${MATHLIB:?Set MATHLIB to the compiled Mathlib v4.19.0 directory}"
H="$(cd "$(dirname "$0")" && pwd)"
cd "$H"
M="$(cd "$MATHLIB" && pwd)"
test "$(tr -d '\r' < "$M/lean-toolchain")" = "leanprover/lean4:v4.19.0"
test "$(tr -d '\r' < lean-toolchain)" = "leanprover/lean4:v4.19.0"
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="$(cd "${MATHLIB_LIB:-$M/.lake/build/lib/lean}" && pwd)"
test -d "$LEAN_PATH/Mathlib"
for d in "$M"/.lake/packages/*/.lake/build/lib/lean; do
  if test -d "$d"; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
out="${1:?Pass an unused output directory, preferably absolute}"
python3 -B verify_lean.py "$out" --jobs "${JOBS:-2}"
cmp "$out/results/lean.json" results/lean.json
cmp "$out/results/axioms.txt" results/axioms.txt
echo 'Lean manifest and axiom reports exactly match the archive.'
