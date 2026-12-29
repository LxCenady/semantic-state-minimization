"""Rebuild the original proof tree with the seven relative-state modules in a scratch copy."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = sorted(HERE.glob("Relative*.lean"))


def sha(path):
    # Git stores text with LF. Normalize Windows source checkouts before
    # comparing digests. Generated graph and root digests stay byte-exact.
    data = path.read_bytes()
    if path.suffix in {".lean", ".py"} and path.name != "ProofTree.lean":
        data = data.replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def stage(folder):
    for part in ("lean", "independent", "advanced"):
        (folder/part).mkdir()
        for p in (ROOT/part).glob("*.lean"):
            shutil.copyfile(p, folder/part/p.name)
    for p in (ROOT/"lean-toolchain", ROOT/"independent/build_tree.py"):
        shutil.copyfile(p,folder/p.relative_to(ROOT))
    for p in MODULES:
        if (folder/"advanced"/p.name).exists():
            raise ValueError("extension shadows an original proof")
        shutil.copyfile(p,folder/"advanced"/p.name)


def summarize(folder):
    build = folder/"independent/build"
    tree = json.loads((build/"dependency_tree.json").read_bytes())
    kernel = json.loads((build/"kernel_graph.json").read_bytes())
    original = json.loads((ROOT/"audit/generated/dependency_tree.json").read_bytes())
    archive = {row["name"]:row for row in original["declarations"]}
    declarations = tree["declarations"]
    modules = {p.stem for p in MODULES}
    new = [row for row in declarations if Path(row["file"]).stem in modules]
    keep = [row for row in declarations if Path(row["file"]).stem not in modules]
    if archive != {row["name"]:row for row in keep}:
        raise ValueError("baseline declaration or direct dependency drift")
    def count(rows):
        return dict(modules=len({r["file"] for r in rows}), declarations=len(rows),
                    theorems=sum(r["kind"] in ("theorem","lemma") for r in rows))
    refs = {p.name:sha(p) for p in MODULES}
    for p in MODULES:
        if sha(folder/"advanced"/p.name) != refs[p.name]:
            raise ValueError("source drift")
    used = [r for r in kernel["constants"] if r["reachable_from_source"]]
    axioms = sorted({s for row in used for s in row["transitive_axioms"]})
    if set(axioms)-{"propext","Classical.choice","Quot.sound"}:
        raise ValueError("unexpected axiom")
    if len(new)+len(keep)!=len(declarations) or count(new)["modules"]!=len(MODULES):
        raise ValueError("missing module")
    paths = sorted({r["file"] for r in keep})
    sources = hashlib.sha256()
    for name in paths:
        sources.update((name+"\n"+sha(folder/name)+"\n").encode("utf-8"))
    return dict(lean=tree["lean"], baseline=count(keep), appended=count(new),
                combined=count(declarations), baseline_declarations_preserved=True,
                baseline_sources_digest=sources.hexdigest(),
                extension_lines=sum(len(p.read_text(encoding="utf-8").splitlines()) for p in MODULES),
                extension_sha256=refs, build_tree_sha256=sha(folder/"independent/build_tree.py"),
                combined_exports={name:sha(build/name) for name in
                                  ("ProofTree.lean","kernel_graph.json","dependency_tree.json")},
                reachable_project_constants=len(used), axioms=axioms,
                extension_declarations=[{k:r[k] for k in ("file","name","line","kind","transitive_axioms")}
                                        for r in new])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib-dir", type=Path, required=True)
    p.add_argument("--work", type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=args.work) as tmp:
        repo=Path(tmp)
        stage(repo)
        subprocess.run([sys.executable, "-B", "independent/build_tree.py",
                        "--mathlib-dir", str(args.mathlib_dir.resolve())], cwd=repo, check=True)
        report = summarize(repo)
    expected = json.loads((HERE/"verification.json").read_bytes())
    if report!=expected:
        raise SystemExit("Different verification ledger. Compare compiler, sources and generated names.")
    print("Combined declarations and three export digests match.",report["combined"])


if __name__=="__main__":
    main()
