"""Produce and check declaration-by-declaration Lean reports, offline."""
from pathlib import Path
import hashlib
import re
import sys

modules = Path("modules.txt").read_text().split()
if len(modules) != 36 or len(set(modules)) != len(modules):
    raise SystemExit("Unexpected module manifest")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

entries = []
sources = []
for name in modules + ["Closure"]:
    src = Path(name + ".lean")
    raw = src.read_text(encoding="utf-8")
    sources.append(f"{sha(src)}  {src}")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by|extern)\b|^set_option", raw, re.M):
        raise SystemExit(f"Unexpected source directive in {src}")
    if name == "Closure":
        continue
    ns = re.search(r"^namespace (\S+)", raw, re.M)[1]
    for m in re.finditer(r"^(?:@\[simp\] )?(theorem|lemma|def|abbrev|structure) (\S+)", raw, re.M):
        line = raw.count("\n", 0, m.start()) + 1
        entries.append((src.name, line, m[1], ns + "." + m[2]))
names = [item[3] for item in entries]
nproofs = sum(kind in ("theorem","lemma") for _, _, kind, _ in entries)
if len(names) != len(set(names)) or len(entries) != 327 or nproofs != 176:
    raise SystemExit("Declaration inventory changed")
if sys.argv[1:] == ["prepare"]:
    Path("SHA256.txt").write_text("\n".join(sources) + "\n")
    Path("AllAxioms.lean").write_text("import Closure\n\n" +
        "".join(f"#print axioms {name}\n" for name in names),encoding="utf-8")
elif sys.argv[1:] == ["check"]:
    standard = {"propext", "Classical.choice", "Quot.sound"}
    raw = Path("AllAxioms.log").read_text(encoding="utf-8")
    seen = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", raw):
        name, deps = m.groups()
        if name in seen:
            raise SystemExit(f"Duplicate report {name}")
        axioms = set(deps.split(", ")) if deps else set()
        if axioms - standard:
            raise SystemExit(f"Unexpected axioms for {name} {axioms - standard}")
        seen[name] = " ".join(sorted(axioms)) or "-"
    if set(seen) != set(names):
        raise SystemExit(f"Report mismatch {set(names) ^ set(seen)}")
    Path("inventory.tsv").write_text("file\tline\tkind\tname\taxioms\n" +
        "".join(f"{f}\t{i}\t{kind}\t{name}\t{seen[name]}\n" for f,i,kind,name in entries),encoding="utf-8")
    print(f"PASS {len(modules)} modules + Closure.lean, {len(entries)} named declarations, "
          f"{nproofs} lemmas/theorems. All reports present and within the standard three.")
else:
    raise SystemExit("Usage: audit.py prepare | check")
