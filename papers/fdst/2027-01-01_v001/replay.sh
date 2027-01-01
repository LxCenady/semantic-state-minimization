#!/usr/bin/env bash
# Run the finite witnesses, or build all proofs in fresh directories as well.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
cd "$ROOT"
case "${1:---finite}" in
  --finite) full=no ;;
  --lean) full=yes ;;
  *) echo 'usage: bash replay.sh [--finite|--lean]' >&2; exit 2 ;;
esac
export PYTHONDONTWRITEBYTECODE=1
U=research/rank-communication
Y=research/state-machines
tmp="$(mktemp -d "${TMPDIR:-/tmp}/fdst-XXXXXX")"
echo "Fresh workspace $tmp"
sha256sum -c --quiet "$HERE/SHA256SUMS"
python3 -B "$U/five.py" > "$tmp/five.json"
cmp "$tmp/five.json" "$U/results/five.json"
bash "$Y/replay.sh" "$tmp/machines"
python3 -B "$Y/check_amortization_v001.py" > "$tmp/finite.json"
cmp "$tmp/finite.json" "$Y/amortized/evidence/finite.json"
echo 'F4, F5 and F6 finite checks and snapshot comparisons passed.'
if [[ "$full" = yes ]]; then
  : "${MATHLIB:?Set MATHLIB to the absolute path of Mathlib v4.19.0}"
  bash "$U/prove.sh" "$tmp/rank"
  bash "$Y/amortized/verify.sh" "$tmp/state"
  cmp "$tmp/state/reports.txt" "$Y/evidence/axioms.txt"
  cmp "$tmp/state/Closure.log" "$Y/amortized/evidence/statements.txt"
  cmp "$tmp/state/AllAxioms.log" "$Y/amortized/evidence/axioms.txt"
  echo 'F4, F5 and F6 Lean builds and report comparisons passed.'
fi
