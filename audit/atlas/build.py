"""Build the offline FDST atlas and its repository preview from audited declarations."""
import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
from html import escape
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SERIES = ROOT / "papers/fdst/2026-12-31_v003"
ACCESS = ROOT / "research/physical-access"
HIST = ROOT / "research/relative-growth"
sys.path.insert(0, str(ROOT / "independent"))
import build_tree

# The reading order and concise section titles are editorial. No edges are inferred here.
GUIDE = {
    "F1": [
        ("Section 1", "Two seals", "relative_one"),
        ("Proposition 1", "Future equivalence", "necessary"),
        ("Equation 1", "Conditional bit width", "fixed_bits_iff"),
        ("Proposition 2", "One numbering at every cutoff", "ordinal_exact"),
        ("Theorem 3", "Directed growth", "relative_growth"),
        ("Lemma 4", "Deep offsets", None),
        ("Section 5", "Composition and zero cost", "triangle"),
        ("Sections 5.1 and 6", "Effective computation", None),
    ],
    "F2": [
        ("Theorem 1", "Preserving fixed summaries", "preserves_every_map"),
        ("Theorem 2", "Two state exponents", "fixed_attained"),
        ("Lemma 3", "Finite labels", "policy_exists"),
        ("Section 3.3", "Eliminating redundant rows", None),
        ("Sections 4 and 5", "Adaptive realization", "affine_realization"),
        ("Section 5.1", "Priority separation", "separation"),
        ("Section 6", "Witness search", None),
    ],
    "F3": [
        ("Theorem 1", "Fixed layouts", None),
        ("Lemma 2", "Slicing", "block_lower"),
        ("Theorem 3", "Uniform joint scaling", "uniform_law"),
        ("Theorem 4", "Address and content split", "minimum_bits"),
        ("Section 7", "The finite frontier", None),
    ],
}
PAPERS = [
    ("F1", "Relative state", "F1-Relative-State.pdf", "Theorem 3"),
    ("F2", "Semantic rank", "F2-Semantic-Rank.pdf", "Theorem 1"),
    ("F3", "Physical access", "F3-Physical-Access.pdf", "Theorem 3"),
]


def require(test, msg):
    if not test:
        raise ValueError(msg)


def run(*args):
    return subprocess.check_output([sys.executable, "-B", *map(str, args)], cwd=ROOT)


def records():
    run(ACCESS / "verify.py", "--sources-only")
    run(SERIES / "replay.py", "--sources-only")
    base = json.loads(run(HIST / "graph.py", "--dump"))["declarations"]
    ext = {p.name for p in HIST.glob("Relative*.lean")}
    for row in base:
        # The unified checker stages these seven files under advanced/.
        if Path(row["file"]).name in ext:
            row["file"] = "research/relative-growth/" + Path(row["file"]).name
    names = build_tree.declarations(sorted((ACCESS / "lean").glob("*.lean")))
    edges = json.loads((HERE / "access.json").read_bytes())
    audit = json.loads((ACCESS / "audit.json").read_bytes())
    require(names.keys() == edges.keys(), "access declarations differ")
    for name, row in names.items():
        require(set(edges[name]) <= names.keys(), name)
        row["dependencies"] = edges[name]
        if row["kind"] in ("theorem", "lemma"):
            row["transitive_axioms"] = audit["reports"][name]
    rows = sorted(base + list(names.values()), key=lambda r: (r["file"], r["line"]))
    graph = {r["name"]: r["dependencies"] for r in rows}
    require(len(rows) == len(graph), "repeated declaration across roots")
    tuple(TopologicalSorter(graph).static_order())
    return rows


def statement(lines, start):
    # Source preview for the 39 entries only. Keep the full binder list.
    parts = []
    for line in lines[start - 1:]:
        if line.lstrip().startswith("let "):
            parts.append(line)
            continue
        content, sep, _ = line.partition(" := ")
        if not sep and line.endswith(" :="):
            content, sep = line[:-3], " :="
        parts.append(content)
        if sep:
            return "\n".join(parts)
    raise ValueError(lines[start - 1])


def atlas():
    rows = records()
    proofs = json.loads((SERIES / "proofs.json").read_bytes())
    files = sorted({r["file"] for r in rows})
    modules = {path: i for i, path in enumerate(files)}
    ids = {r["name"]: i for i, r in enumerate(rows)}
    nodes, examples, claims = [], {}, []
    for row in rows:
        name, path, line = row["name"], row["file"], row["line"]
        nodes.append([name, modules[path], line, row["kind"], [ids[k] for k in row["dependencies"]]])
        if name in proofs["entrypoints"]:
            info = proofs["entrypoints"][name]
            require(path == info["source"] and line == info["line"], name)
            require(sorted(row["transitive_axioms"]) == sorted(info["axioms"]), name)
            lines = (ROOT / path).read_text(encoding="utf8").splitlines()
            examples[ids[name]] = statement(lines, line)
    by_key = {(c["paper"], c["claim"]): c for c in proofs["claims"]}
    for p, guide in GUIDE.items():
        for label, title, focus in guide:
            item = by_key.pop((p, label))
            entries = item["entrypoints"]
            selected = [ids[k] for k in entries if k.rsplit(".", 1)[-1] == focus]
            require(len(selected) == int(bool(entries)), p + " " + label)
            claims.append(dict(paper=p, label=label, title=title, status=item["status"],
                               detail=item["scope"], entries=[ids[k] for k in entries],
                               focus=selected[0] if selected else None))
    require(not by_key and len(examples) == len(proofs["entrypoints"]), "unmapped entry")
    local = [i for i, path in enumerate(files)
             if path in proofs["modules"] or path.startswith("research/physical-access/lean/")]
    for p, _, pdf, _ in PAPERS:
        require((SERIES / pdf).is_file(), pdf)
        start = [i for c in claims if c["paper"] == p for i in c["entries"]]
        seen = reach(nodes, start)
        paths = {files[nodes[i][1]] for i in seen}
        require(all(path in proofs["modules"] and p in proofs["modules"][path]["used_by"]
                    for path in paths), p + " declaration outside compiled closure")
    return dict(version=SERIES.name, papers=PAPERS, claims=claims,
                nodes=nodes, files=files, local=local, statements=examples)


def reach(nodes, starts):
    visited, todo = set(), list(starts)
    while todo:
        i = todo.pop()
        if i not in visited:
            visited.add(i)
            todo.extend(nodes[i][4])
    return visited


def split(groups, x, y, w, h):
    """Binary area partition. Leaves are ordered by module and then by source line."""
    if len(groups) == 1:
        yield groups[0][0], x, y, w, h
        return
    total, t = sum(g[1] for g in groups), 0
    for k, (_, count) in enumerate(groups, 1):
        t += count
        if 2 * t >= total:
            if k > 1 and 2 * t - count > total:
                k, t = k - 1, t - count
            break
    f = t / total
    if w >= h:
        left, right = (x, y, w*f, h), (x+w*f, y, w*(1-f), h)
    else:
        left, right = (x, y, w, h*f), (x, y+h*f, w, h*(1-f))
    yield from split(groups[:k], *left)
    yield from split(groups[k:], *right)


def preview(data):
    nodes = data["nodes"]
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1116" height="348" viewBox="0 0 1116 348">',
           '<title>FDST proof atlas. Named declarations reached from each paper’s selected Lean entries.</title>',
           '<rect width="1116" height="348" fill="#fff"/>',
           '<g font-family="Arial, sans-serif" fill="#141B25">']
    for col, (p, title, _, _) in enumerate(PAPERS):
        x = 20 + col*369
        roots = {i for c in data["claims"] if c["paper"] == p for i in c["entries"]}
        seen = reach(nodes, roots)
        groups = defaultdict(list)
        for i in sorted(seen):
            groups[nodes[i][1]].append(i)
        out.extend([f'<text x="{x}" y="36" font-size="21" font-weight="bold">{p}   ·   {title}</text>',
                    f'<text x="{x}" y="60" font-size="14">{len(roots)} entries · {len(seen)} declarations · {len(groups)} modules</text>'])
        blocks = sorted(((m, len(v)) for m, v in groups.items()), key=lambda g: -g[1])
        for m, a, b, w, h in split(blocks, x, 80, 338, 201):
            tiles = [(i, 1) for i in groups[m]]
            for i, l, t, u, v in split(tiles, a+1, b+1, w-2, h-2):
                color = "#CF2C2F" if i in roots else "#4B6EB1" if nodes[i][3] in ("lemma", "theorem") else "#8DCEF7"
                out.append(f'<rect x="{l:.2f}" y="{t:.2f}" width="{u-1:.2f}" height="{v-1:.2f}" fill="{color}">'
                           f'<title>{escape(nodes[i][0])}</title></rect>')
    for x, color, label in [(20, "#CF2C2F", "Paper entry"), (184, "#4B6EB1", "Other theorem or lemma"),
                            (431, "#8DCEF7", "Definition or type")]:
        out.append(f'<rect x="{x}" y="306" width="14" height="14" fill="{color}"/>'
                   f'<text x="{x+22}" y="319" font-size="15">{label}</text>')
    out.append('<text x="1097" y="319" font-size="14" text-anchor="end">One tile per declaration · grouped by source module</text>')
    return "\n".join(out + ["</g>", "</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate both atlas files.")
    args = parser.parse_args()
    data = atlas()
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    template = (HERE / "template.html").read_text(encoding="utf8")
    require(template.count("@@DATA@@") == 1, "missing data marker")
    for name, contents in [("proof-map.html", template.replace("@@DATA@@", payload)),
                           ("proof-map.svg", preview(data))]:
        f = SERIES / name
        if args.write:
            f.write_text(contents, encoding="utf8", newline="\n")
        require(f.read_text(encoding="utf8") == contents, name + " is stale")
    print(f'Atlas OK. {len(data["nodes"])} declarations, {len(data["files"])} modules, '
          f'{sum(len(n[4]) for n in data["nodes"])} direct references, {len(data["statements"])} paper entries.')


if __name__ == "__main__":
    main()
