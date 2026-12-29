"""Reassemble the combined declaration DAG from the baseline and a small edge delta.

No Lean installation is required for this provenance check. Only the full
recheck.py run recompiles the proofs and re-exports kernel dependencies.
"""
from argparse import ArgumentParser
import graphlib
import hashlib
import json
from pathlib import Path
import sys
import tempfile

from recheck import HERE, ROOT, MODULES, sha, stage

sys.path.insert(0, str(ROOT/"independent"))
import build_tree


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def verify():
    ledger = json.loads((HERE/"verification.json").read_bytes())
    base = json.loads((ROOT/"audit/generated/dependency_tree.json").read_bytes())
    core = {row["name"]:row for row in base["declarations"]}
    extra = {row["name"]:row for row in ledger["extension_declarations"]}
    edges = json.loads((HERE/"dependencies.json").read_bytes())
    require(base["lean"] == ledger["lean"], "Lean release mismatch")
    require(set(extra) == set(edges) and not core.keys() & extra.keys(), "declaration inventory drift")
    require(sha(ROOT/"independent/build_tree.py") == ledger["build_tree_sha256"], "builder drift")
    require({p.name:sha(p) for p in MODULES} == ledger["extension_sha256"], "extension drift")
    require(sum(len(p.read_text("utf-8").splitlines()) for p in MODULES) == ledger["extension_lines"],
            "line count drift")
    hashes = hashlib.sha256()
    for name in sorted({row["file"] for row in core.values()}):
        hashes.update((name+"\n"+sha(ROOT/name)+"\n").encode())
    require(hashes.hexdigest() == ledger["baseline_sources_digest"], "base source drift")
    with tempfile.TemporaryDirectory() as d:
        folder = Path(d)
        stage(folder)
        build_tree.ROOT = folder
        files = build_tree.sources(True)
        manifest = build_tree.declarations(files)
        require(set(manifest) == set(core) | set(extra), "source declaration drift")
        root = build_tree.root_source(files, manifest)
        expected = ledger["combined_exports"]
        require(hashlib.sha256(root.encode()).hexdigest() == expected["ProofTree.lean"],
                "combined root mismatch")
    for name, row in manifest.items():
        recorded = extra[name] if name in extra else core[name]
        require(all(recorded[k] == v for k,v in row.items()), "location drift: "+name)
        row["dependencies"] = edges[name] if name in extra else recorded["dependencies"]
        row["transitive_axioms"] = recorded["transitive_axioms"]
        require(set(row["dependencies"]) <= manifest.keys(), "dangling edge")
        require(set(row["transitive_axioms"]) <= {"propext","Classical.choice","Quot.sound"},
                "unknown reported axiom")
    tuple(graphlib.TopologicalSorter({n:r["dependencies"] for n,r in manifest.items()}).static_order())
    for key, rows in [("baseline",core), ("appended",extra), ("combined",manifest)]:
        stats = dict(modules=len({r["file"] for r in rows.values()}), declarations=len(rows),
                     theorems=sum(r["kind"] in {"lemma","theorem"} for r in rows.values()))
        require(stats == ledger[key], key+" count drift")
    graph = dict(lean=base["lean"], declarations=list(manifest.values()))
    data = (json.dumps(graph, indent=2)+"\n").encode()
    require(hashlib.sha256(data).hexdigest() == expected["dependency_tree.json"], "graph digest drift")
    return data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--dump", action="store_true", help="Write the full declaration DAG to stdout")
    args = parser.parse_args()
    result = verify()
    if args.dump:
        sys.stdout.buffer.write(result)
    else:
        print("Baseline and extension sources, combined root and declaration graph match the ledger.")
