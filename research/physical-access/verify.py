"""Verify the standalone FDST access proofs with Lean 4.19.0 and Mathlib.
All generated files live in an empty temporary directory. No download or project build is needed.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SRC = HERE / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"E83.Limit.uniform_law", "E83.Prefix.minimum_bits"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inputs(expected):
    files = {p.stem: p for p in SRC.glob("*.lean")}
    require(files.keys() == expected["modules"].keys(), "Module inventory differs from audit.json")
    pending, names, sources = {}, {}, {}
    for m, path in sorted(files.items()):
        raw = path.read_bytes().replace(b"\r\n", b"\n")
        src = raw.decode("utf-8")
        require(sha256(raw).hexdigest() == expected["modules"][m]["sha256"], f"Source mismatch: {path.name}")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b|set_option.*warningAsError", src),
                f"Excluded token in {m}")
        ns, = re.findall(r"^namespace (\S+)", src, re.M)
        declared = [ns + "." + t for t in re.findall(r"^(?:theorem|lemma) (\S+)", src, re.M)]
        checks = re.findall(r"^#print axioms (\S+)", src, re.M)
        require(sorted(declared) == sorted(checks) and declared, f"Declaration/report mismatch: {m}")
        imports = set(re.findall(r"^import (\S+)", src, re.M))
        pending[m] = {n for n in imports if not n.startswith("Mathlib.")}
        require(pending[m] <= files.keys(), f"Nonlocal project import in {m}")
        names[m], sources[m] = declared, raw
    order = []
    while pending:
        ready = sorted(k for k, deps in pending.items() if deps <= set(order))
        require(ready, "Import cycle")
        for k in ready:
            order.append(k)
            del pending[k]
    flat = [s for m in order for s in names[m]]
    require(len(set(flat)) == len(flat) and set(flat) == expected["reports"].keys(), "Declaration set mismatch")
    require(REQUIRED <= set(flat), "Missing main theorem")
    require(len(flat) == expected["theorem_count"] and len(files) == expected["module_count"], "Bad count")
    return order, names, sources


def rebuild(lean, mathlib, temp, order, names, sources):
    shutil.copyfile(HERE / "lean-toolchain", temp / "lean-toolchain")
    build = mathlib / ".lake/build/lib/lean"
    require(build.is_dir(), "Missing compiled Mathlib. See README.md.")
    pin = (HERE / "lean-toolchain").read_text().strip()
    require((mathlib / "lean-toolchain").read_text().strip() == pin, "Mathlib toolchain mismatch")
    paths = [temp, build, *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

    def run(*args):
        p = subprocess.run([lean, *args], cwd=temp, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        require(p.returncode == 0 and "warning:" not in p.stdout, p.stdout)
        return p.stdout.strip()

    version = run("--version")
    require("version 4.19.0," in version and "6caaee842e94" in version, version)
    flags = ["-j2", "-DwarningAsError=true"]
    modules, flat = {}, []
    for m in order:
        data = sources[m]
        (temp / (m + ".lean")).write_bytes(data)
        run(*flags, "-o", m + ".olean", m + ".lean")
        modules[m] = {"sha256": sha256(data).hexdigest(), "lines": len(data.decode().splitlines()),
                      "theorems": len(names[m])}
        print(f"Compiled {m} ({len(names[m])} reports)", flush=True)
        flat.extend(names[m])
    root = [f"import {m}" for m in order] + [f"#print axioms {n}" for n in flat]
    (temp / "Root.lean").write_text("\n".join(root) + "\n", encoding="utf-8")
    output = run(*flags, "-o", "Root.olean", "Root.lean")
    checked = {}
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        require(match is not None, line)
        name, axioms = match.groups()
        ax = sorted(q.strip() for q in axioms.split(",")) if axioms else []
        require(set(ax) <= ALLOWED and name not in checked, line)
        checked[name] = ax
    require(set(checked) == set(flat), "Combined root has missing or extra reports")
    return {"lean": version, "module_count": len(modules), "modules": modules, "theorem_count": len(flat),
            "axioms_used": sorted({a for values in checked.values() for a in values}), "reports": checked}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib-dir", type=Path, help="Path to the compiled Mathlib v4.19.0 checkout")
    p.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    p.add_argument("--work", type=Path, help="Parent for a fresh temporary directory")
    p.add_argument("--sources-only", action="store_true", help="Check source inventory only. Does not run Lean.")
    args = p.parse_args()
    expected = json.loads((HERE / "audit.json").read_bytes())
    args_in = inputs(expected)
    print(f"Source inventory OK: {expected['module_count']} modules, {expected['theorem_count']} declarations.")
    if args.sources_only:
        print("No Lean compilation requested.")
        return
    if args.mathlib_dir is None:
        p.error("--mathlib-dir is required for compilation")
    exe = shutil.which(args.lean)
    require(exe, "Lean 4.19.0 required on PATH or via --lean")
    with TemporaryDirectory(prefix="fdst-access-", dir=args.work) as work:
        actual = rebuild(str(Path(exe).absolute()), args.mathlib_dir.resolve(), Path(work), *args_in)
    # Platform-specific version strings may differ. The exact Lean commit was checked above.
    for k in expected:
        if k != "lean":
            require(actual[k] == expected[k], f"Combined ledger mismatch: {k}")
    print(actual["lean"])
    print("All modules, theorem reports and axioms agree with audit.json.")


if __name__ == "__main__":
    main()
