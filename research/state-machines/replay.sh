#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D="$1"
test ! -e "$D"
mkdir -p "$D"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
python3 -B -c 'import sys; assert sys.version_info >= (3,10) and __debug__'
python3 -B test_fdsm.py
python3 -B ring.py > "$D/ring.json"
python3 -B covers.py > "$D/covers.json"
python3 -B template.py --max-n 5 > "$D/template.json"
python3 -B fdsm.py compile flip.json --reply-bits 1 > "$D/flip.json"
python3 -B fdsm.py compile archive.json > "$D/archive.json"
python3 -B - <<'PY' > "$D/ranking.json"
from fdsm import design, channel
import json
m,_,s,rounds,curve=design()
print(json.dumps(dict(steps=rounds,cut_search=curve,migration={u:{v:channel(m,a,b).worst
      for v,b in s.items()} for u,a in s.items()}),indent=2))
PY
for f in "$D"/*.json; do
    if [[ -f "evidence/$(basename "$f")" ]]; then cmp "$f" "evidence/$(basename "$f")"; fi
done
(cd "$D"; sha256sum *.json)
