#!/usr/bin/env python3
"""Compile the proof tree and export direct dependencies and transitive axioms."""

import argparse
import graphlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPORTS = ("ProofTree.lean", "dependency_tree.json", "dependency_tree.dot", "kernel_graph.json")
DECL = re.compile(
    r"^(?:@\[[^\]\n]+\]\s*)*(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|opaque|axiom)\s+([\w.']+)"
)


def sources(advanced):
    dirs = ["lean", "independent"] + (["advanced"] if advanced else [])
    files = [p for d in dirs for p in sorted((ROOT / d).glob("*.lean"))]
    # Standalone executable drivers have a main and import the proof tree.
    # Check these through their --run modes, outside both library roots.
    files = [p for p in files if p.name not in {"OrderedReplay.lean"}]
    stems = {p.stem: p for p in files}
    if len(stems) != len(files) or "ProofTree" in stems:
        raise SystemExit("Duplicate or reserved project module")
    imports = {p: re.findall(r"^import\s+([\w.]+)", p.read_text("utf-8"), re.M) for p in files}
    ordered = []
    while files:
        ready = [p for p in files if all(d not in stems or stems[d] in ordered for d in imports[p])]
        if not ready:
            raise SystemExit("Project import cycle")
        for p in ready:
            ordered.append(p)
            files.remove(p)
    return ordered


def declarations(files):
    # A source index for this repository's named, unindented declarations.
    # Provenance and dependencies are checked against the imported kernel constants below.
    manifest = {}
    for src in files:
        stack = []
        for i, line in enumerate(src.read_text("utf-8").splitlines(), 1):
            if match := re.fullmatch(r"namespace\s+([\w.]+)\s*", line):
                stack.extend(match[1].split("."))
            elif match := re.fullmatch(r"end\s+([\w.]+)\s*", line):
                parts = match[1].split(".")
                if stack[-len(parts):] == parts:
                    del stack[-len(parts):]
            elif match := DECL.match(line):
                name = ".".join([*stack, match[2]])
                if name in manifest or match[1] == "axiom":
                    raise SystemExit(f"Duplicate declaration or project axiom at {src.name}:{i}")
                manifest[name] = dict(name=name, kind=match[1], file=src.relative_to(ROOT).as_posix(), line=i)
    return manifest


def root_source(files, manifest):
    imports = "\n".join("import " + f.stem for f in files)
    names = ",\n  ".join("`" + n for n in manifest)
    mods = ", ".join("`" + p.stem for p in files)
    return (imports + "\nimport Lean\nopen Lean Elab Command\n\n"
            + "def auditedDecls : List Name := [\n  " + names + "\n]\n"
            + "def sourceModules : List Name := [" + mods + "]\n" + ROOT_CHECK)


ROOT_CHECK = """
run_cmd do
  let env ← getEnv
  for n in auditedDecls do
    let some _ := env.find? n | throwError m!"Missing declaration: {n}"
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless sourceModules.contains modName do continue
    let deps := info.getUsedConstantsAsSet.toList.filter (· != n)
    let axs ← Lean.collectAxioms n
    if auditedDecls.contains n then
      if axs.any (fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)) then
        throwError m!"Unexpected axiom: {n}: {axs}"
    liftIO <| IO.println ("KERNEL|" ++ n.toString ++ "|" ++ modName.toString ++ "|" ++
      String.intercalate "," (deps.map Name.toString) ++ "|" ++
      String.intercalate "," (axs.toList.map Name.toString))
"""


def export(build, version, manifest, output):
    kernel = {}
    for line in output.splitlines():
        if not line.startswith("KERNEL|"):
            continue
        _, name, module, deps, axs = line.split("|")
        if name in kernel:
            raise SystemExit(f"Duplicate kernel constant {name}")
        kernel[name] = dict(name=name, module=module, dependencies=sorted(filter(None, deps.split(","))),
                            transitive_axioms=sorted(filter(None, axs.split(","))))
    for name, decl in manifest.items():
        if name not in kernel or kernel[name]["module"] != Path(decl["file"]).stem:
            raise SystemExit(f"Missing or wrong source module for {name}")
        decl["dependencies"] = [d for d in kernel[name]["dependencies"] if d in manifest]
        decl["transitive_axioms"] = kernel[name]["transitive_axioms"]
    tuple(graphlib.TopologicalSorter({n: d["dependencies"] for n, d in manifest.items()}).static_order())
    todo, reachable = list(manifest), set()
    while todo:
        name = todo.pop()
        if name in reachable or name not in kernel:
            continue
        reachable.add(name)
        todo.extend(kernel[name]["dependencies"])
        extra = set(kernel[name]["transitive_axioms"]) - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms reachable through {name}: {sorted(extra)}")
    for name, row in kernel.items():
        row["reachable_from_source"] = name in reachable
    data = dict(lean=version, constants=[kernel[n] for n in sorted(kernel)],
                reachable_source_constants=len(reachable), outside_source_closure=len(kernel)-len(reachable))
    (build / "kernel_graph.json").write_text(json.dumps(data, indent=2) + "\n", "utf-8")
    data = dict(lean=version, declarations=list(manifest.values()))
    (build / "dependency_tree.json").write_text(json.dumps(data, indent=2) + "\n", "utf-8")
    dot = ["digraph ProofTree {", "  rankdir=LR;"]
    count = 0
    for name, row in manifest.items():
        proof = row["kind"] in ("theorem", "lemma")
        count += proof
        shape = "box" if proof else "ellipse"
        dot.append(f"  {json.dumps(name)} [shape={shape}];")
        dot.extend(f"  {json.dumps(name)} -> {json.dumps(d)};" for d in row["dependencies"])
    (build / "dependency_tree.dot").write_text("\n".join([*dot, "}", ""]), "utf-8")
    print(f"Unified root checked {len(manifest)} declarations including {count} theorems/lemmas.")
    print(f"Allowed axioms only across {len(reachable)} reachable project constants "
          f"({len(kernel)} total exported).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-dir", type=Path, help="Include advanced proofs with Mathlib v4.19.0")
    parser.add_argument("--check-export", action="store_true", help="Compare fresh graphs and root with audit/generated")
    parser.add_argument("--check-boolean", action="store_true",
                        help="Also replay Lean versus Python Boolean answers (requires islpy)")
    parser.add_argument("--check-ordered", action="store_true",
                        help="Compare executable Lean dictionaries with independent enumeration")
    args = parser.parse_args()
    if args.check_ordered and not args.mathlib_dir:
        parser.error("--check-ordered requires --mathlib-dir")
    if args.check_boolean and not args.mathlib_dir:
        parser.error("--check-boolean requires --mathlib-dir")
    if args.check_export and not args.mathlib_dir:
        parser.error("--check-export requires --mathlib-dir")
    lean = shutil.which(os.environ.get("LEAN") or "lean")
    if not lean:
        raise SystemExit("Lean 4.19.0 required. Set LEAN to the executable.")
    lean = Path(lean).absolute()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise SystemExit(version)
    print(version, flush=True)
    files = sources(bool(args.mathlib_dir))
    manifest = declarations(files)
    build = ROOT / "independent" / ("build" if args.mathlib_dir else "build-std")
    build.mkdir(exist_ok=True)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    libs = []
    if args.mathlib_dir:
        mathlib = args.mathlib_dir.resolve()
        if (mathlib / "lean-toolchain").read_text().strip() != (ROOT / "lean-toolchain").read_text().strip():
            raise SystemExit("Mathlib toolchain mismatch")
        env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
        raw = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, env=env, text=True)
        libs = [str((mathlib / p).resolve()) for p in raw.strip().split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp, *libs])
        root = Path(tmp) / "ProofTree.lean"
        root.write_text(root_source(files, manifest), "utf-8")
        for src in [*files, root]:
            args_out = [] if src == root else ["-o", str(Path(tmp) / (src.stem + ".olean"))]
            proc = subprocess.run([lean, *args_out, src.name], cwd=src.parent, env=env,
                                  encoding="utf-8", capture_output=True)
            log = proc.stdout + proc.stderr
            (build / (src.stem + ".log")).write_text(log, "utf-8")
            if proc.returncode or re.search(r"sorryAx|warning:", log):
                print("\n".join(l for l in log.splitlines() if not l.startswith("KERNEL|"))[:4000])
                raise SystemExit(f"Compile error or warning: {src.name}")
            print(f"Compiled {src.stem}", flush=True)
        export(Path(tmp), version, manifest, proc.stdout)
        if args.check_boolean:
            subprocess.run([sys.executable, "-E", "-B", "checks/boolean_check.py",
                            "--compare-lean", str(lean)], cwd=ROOT, env=env, check=True)
            print("Lean and Python Boolean traces match.", flush=True)
        if args.check_ordered:
            got = subprocess.check_output([sys.executable, "-E", "-B", "checks/ordered_check.py",
                                           "--compare-lean", str(lean)], cwd=ROOT, env=env, text=True)
            if json.loads(got) != json.loads((ROOT / "evidence/ordered_check.json").read_text("utf-8")):
                raise SystemExit("Ordered replay differs from recorded evidence")
            print("Lean and enumerated ordered traces match.", flush=True)
        for f in EXPORTS:
            if args.check_export and (Path(tmp) / f).read_bytes() != (ROOT / "audit/generated" / f).read_bytes():
                raise SystemExit(f"Export mismatch: {f}")
        for f in EXPORTS:
            (Path(tmp) / f).replace(build / f)
    if args.check_export:
        print("Root and all three graphs match the published export.")


if __name__ == "__main__":
    main()
