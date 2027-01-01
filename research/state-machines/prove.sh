#!/usr/bin/env bash
# Lean 4.19.0. Rebuild three dependencies from the older, read-only sources.
set -euo pipefail
H="$(cd "$(dirname "$0")" && pwd)"
T="${1:?pass an unused absolute working directory}"
: "${MATHLIB:?pass the absolute path of compiled mathlib v4.19.0}"
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="${MATHLIB_LIB:-$MATHLIB/.lake/build/lib/lean}"
for path in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$path" ]]; then LEAN_PATH="$LEAN_PATH:$path"; fi
done
export LEAN_NUM_THREADS=2
test ! -e "$T"
mkdir -p "$T"
cp "$H/../../lean/Core.lean" "$T/FdstCore.lean"
cp "$H/../rank-communication/lean/E84Base.lean" "$H/../rank-communication/lean/E84Projection.lean" "$H/FDSM.lean" "$H/Ring.lean" "$H/Cover.lean" "$H/Split.lean" "$H/Upper.lean" "$H/Migration.lean" "$T/"
cd "$T"
sha256sum -c <<'EOF'
9b0414e86f6595cb7e9c49e7f8067ad27099939d9b9ab4f41c7626347701934e  FdstCore.lean
59eec2f3d1a6b6e39ac4d7da9d5cd9fd560e24e8bf3144718dcd5ffbae6d0235  E84Base.lean
a92987d146d734ec89a06528d457cf49ffc53c727cc52247b2106b60fb55aa9f  E84Projection.lean
EOF
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version | grep 'version 4.19.0,'
for mod in FdstCore E84Base E84Projection FDSM Ring Cover Split Upper Migration; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
done
sha256sum FDSM.lean Ring.lean Cover.lean Split.lean Upper.lean Migration.lean
cat FDSM.log Ring.log Cover.log Split.log Upper.log Migration.log | tee reports.txt
python3 - <<'PY'
from pathlib import Path
import re
text=Path('reports.txt').read_text()
reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
expected=set()
for mod in ('FDSM','Ring','Cover','Split','Upper','Migration'):
    source=Path(mod+'.lean').read_text()
    namespace=re.search(r'^namespace (\w+)',source,re.M)[1]
    expected.update(namespace+'.'+n for n in re.findall(r'^#print axioms (\w+)',source,re.M))
if len(reports)!=21 or {k for k,_ in reports} != expected:
    raise SystemExit('missing or extra axiom reports')
for name,items in reports:
    if set(items.split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('additional axiom in '+name)
print('PASS: 21 expected declarations and axiom sets')
PY
if grep -E '(sorryAx|ofReduceBool|\baxiom\b|\bsorry\b|\badmit\b)' FDSM.log Ring.log Cover.log Split.log Upper.log Migration.log FDSM.lean Ring.lean Cover.lean Split.lean Upper.lean Migration.lean; then exit 1; fi
