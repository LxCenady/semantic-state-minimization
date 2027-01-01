#!/usr/bin/env bash
# Run from any directory. OUT is a new absolute directory on the Linux filesystem.
set -euo pipefail
H="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:?provide a new absolute output directory}"
: "${MATHLIB:?path to mathlib v4.19.0}"
[[ "$OUT" = /* && ! -e "$OUT" ]]
export LEAN_NUM_THREADS=2
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="${MATHLIB_LIB:-$MATHLIB/.lake/build/lib/lean}"
test -f "$LEAN_PATH/Mathlib/Analysis/Subadditive.olean" || {
  echo 'Mathlib.Analysis.Subadditive needs to be built in your Mathlib v4.19.0 library.' >&2
  exit 1
}
for pkg in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$pkg" ]]; then LEAN_PATH="$LEAN_PATH:$pkg"; fi
done
export LEAN_PATH
bash "$H/../prove.sh" "$OUT"
cd "$OUT"
export LEAN_PATH="$PWD:$LEAN_PATH"
cp "$H"/*.lean "$H"/modules.txt "$H"/audit.py .
python3 audit.py prepare
build() {
  local mod
  for mod in "$@"; do
    echo "checking $mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 ||
      { cat "$mod.log"; return 1; }
  done
}
build Ranks Select Tensor Compile Fibre
build Stars Blocks Tile Partition Extra StarMachine Disclosure Count Seeds Cut Cases Rare Sieve Probability &
worker1=$!
build Cube Share Rate Symmetry DirectSum Letter ProbeBound World Transcript Profile Family Extremal Order Threshold BatchLimit Minimal Bits &
worker2=$!
rc=0
wait "$worker1" || rc=1
wait "$worker2" || rc=1
[[ $rc == 0 ]]
while read -r mod; do test -s "$mod.olean"; done < modules.txt
build Closure AllAxioms
sha256sum -c SHA256.txt >/dev/null
python3 audit.py check
if [[ -f "$H/evidence/inventory.tsv" ]]; then
  diff -u "$H/evidence/inventory.tsv" inventory.tsv
  diff -u "$H/evidence/SHA256.txt" SHA256.txt
fi
