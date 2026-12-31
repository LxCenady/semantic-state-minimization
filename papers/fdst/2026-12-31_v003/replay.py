"""Check the FDST preprint proof map and compile its selected Lean dependencies.

Examples:
  python3 replay.py --mathlib-dir /path/to/mathlib4
  python3 replay.py --paper F2 --mathlib-dir /path/to/mathlib4
  python3 replay.py --sources-only
"""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, error):
    if not ok:
        raise SystemExit(error)


def read_inputs(ledger, paper):
    check(ledger["version"] == HERE.name, "Expected the versioned paper directory.")
    modules, paths = {}, {}
    for name, info in ledger["modules"].items():
        if paper and paper not in info["used_by"]:
            continue
        path = ROOT / name
        check(path.resolve().is_relative_to(ROOT) and path.suffix == ".lean", name)
        raw = path.read_bytes().replace(b"\r\n", b"\n")
        check(sha256(raw).hexdigest() == info["sha256"], "Different source: " + name)
        check(path.stem not in modules, "Duplicate import name: " + path.stem)
        modules[path.stem] = raw.decode("utf-8")
        paths[name] = path.stem
    graph = {}
    for key, src in modules.items():
        imports = re.findall(r"^import\s+(\S+)", src, re.M)
        deps = {n for n in imports if n.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init", "Batteries"}}
        check(deps <= modules.keys(), f"Incomplete imports for {key}: {deps - modules.keys()}")
        graph[key] = sorted(deps)
    names = {}
    for item in ledger["claims"]:
        if paper and paper != item["paper"]:
            continue
        check(item["status"] in ("paper", "model", "formal"), "Unknown proof status")
        check((item["status"] == "paper") == (not item["entrypoints"]), "Incorrect evidence class")
        for name in item["entrypoints"]:
            d = ledger["entrypoints"][name]
            src = modules[paths[d["source"]]].splitlines()[d["line"] - 1]
            check(name.split(".")[-1] in src, "Bad location: " + name)
            check(set(d["axioms"]) <= STANDARD, "Axiom outside allowlist: " + name)
            names[name] = sorted(d["axioms"])
    check(names and modules, "No matching proof targets")
    if paper is None:
        check(names.keys() == ledger["entrypoints"].keys(), "Unmapped theorem")
    return list(TopologicalSorter(graph).static_order()), modules, names


def compile_proofs(lean, mathlib, work, order, modules, names):
    check((mathlib / "lean-toolchain").read_text().strip() == (ROOT / "lean-toolchain").read_text().strip(),
          "Mismatched Mathlib toolchain")
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    base = mathlib / ".lake/build/lib/lean"
    check(base.is_dir(), "Build or cache Mathlib first. See README.md.")
    paths = [work, base, *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

    def run(*args):
        result = subprocess.run([lean, *args], env=env, cwd=work, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        check(result.returncode == 0 and "warning:" not in result.stdout, result.stdout)
        return result.stdout.strip()

    version = run("--version")
    check("version 4.19.0," in version and "6caaee842e94" in version, version)
    print(version, flush=True)
    flags = ["-j2", "-DwarningAsError=true"]
    for key in order:
        (work / (key + ".lean")).write_text(modules[key], encoding="utf-8", newline="\n")
        run(*flags, "-o", key + ".olean", key + ".lean")
        print("Compiled", key, flush=True)
    root = [f"import {m}" for m in order] + [f"#print axioms {name}" for name in names]
    (work / "FDSTRoot.lean").write_text("\n".join(root) + "\n", encoding="utf-8", newline="\n")
    output = run(*flags, "FDSTRoot.lean")
    actual = {}
    for line in output.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        check(m is not None and m[1] not in actual, "Invalid report: " + line)
        actual[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    check(actual.keys() == names.keys(), "The set of axiom reports changed.")
    for name in names:
        check(actual[name] == names[name], f"Different axioms for {name}: {actual[name]}")
    print(f"FDSTRoot checked {len(names)} entrypoints across {len(modules)} source modules.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--paper", choices=["F1", "F2", "F3"])
    p.add_argument("--sources-only", action="store_true")
    p.add_argument("--work", type=Path)
    p.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    p.add_argument("--mathlib-dir", type=Path)
    args = p.parse_args()
    ledger = json.loads((HERE / "proofs.json").read_bytes())
    order, modules, names = read_inputs(ledger, args.paper)
    print(f"Source checks: {len(names)} entries, {len(modules)} modules.", flush=True)
    if args.sources_only:
        print("Source-only mode. Lean was not invoked.")
        return
    if args.mathlib_dir is None:
        p.error("Specify --mathlib-dir for proof checking.")
    exe = shutil.which(args.lean)
    check(exe, "Lean 4.19.0 is required on PATH or via --lean.")
    with TemporaryDirectory(dir=args.work, prefix="fdst-") as tmp:
        compile_proofs(str(Path(exe).absolute()), args.mathlib_dir.resolve(), Path(tmp), order, modules, names)


if __name__ == "__main__":
    main()
