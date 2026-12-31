"""Rebuild the direct declaration edges for the standalone physical-access proofs."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ACCESS = ROOT / "research/physical-access"
DEST = HERE / "access.json"


def rebuild(mathlib, parent):
    subprocess.run([sys.executable, "-B", str(ACCESS / "verify.py"), "--sources-only"], check=True)
    audit = json.loads((ACCESS / "audit.json").read_bytes())
    with TemporaryDirectory(prefix="fdst-graph-", dir=parent) as d:
        tree = Path(d)
        # Keep the two unrelated Selector modules out of each other's search paths.
        (tree / "independent").mkdir()
        (tree / "advanced").mkdir()
        shutil.copytree(ACCESS / "lean", tree / "lean")
        shutil.copyfile(ACCESS / "lean-toolchain", tree / "lean-toolchain")
        shutil.copyfile(ROOT / "independent/build_tree.py", tree / "independent/build_tree.py")
        subprocess.run([sys.executable, "-B", "independent/build_tree.py",
                        "--mathlib-dir", str(mathlib.resolve())], cwd=tree, check=True)
        data = json.loads((tree / "independent/build/dependency_tree.json").read_bytes())
    reports = {r["name"]: sorted(r["transitive_axioms"]) for r in data["declarations"]
               if r["kind"] in ("lemma", "theorem")}
    if reports != {k: sorted(v) for k, v in audit["reports"].items()}:
        raise ValueError("F3 theorem inventory or transitive axioms differ from audit.json")
    result = {r["name"]: r["dependencies"] for r in data["declarations"]}
    return (json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-dir", type=Path, required=True)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--write", action="store_true", help="Refresh the F3 edge ledger.")
    args = parser.parse_args()
    output = rebuild(args.mathlib_dir, args.work)
    if args.write:
        DEST.write_bytes(output)
    if DEST.read_bytes().replace(b"\r\n", b"\n") != output:
        raise SystemExit("F3 edge ledger mismatch.")
    print("Access declaration graph and all F3 axiom reports agree.")


if __name__ == "__main__":
    main()
