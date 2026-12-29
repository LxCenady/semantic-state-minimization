"""Exhaustive small answer books for ordered unary queries.

Use the distinct set of sorted assignments, then sort by a structural key.
No counting recursion, terminal weights or rank/unrank implementation is used.
--compare-lean executes the Lean reference on the same books.
--trace saves only the successfully matched synthetic input/output pairs.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement, groupby, product
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def squeeze(xs):
    return tuple(x for x, _ in groupby(xs))


def patterns(m):
    # First appearances are in canonical order up to renaming.
    if not m:
        yield ()
        return
    for xs in patterns(m-1):
        for a in range(max(xs, default=-1)+2):
            yield xs+(a,)


def runs_key(cells, word, cursor=0):
    # Number of runs, leftmost embedding, then colex on the internal ends.
    places, ends = [], []
    for j, x in enumerate(word):
        if j == 0 or x != word[j-1]:
            if j:
                ends.append(j-1)
            i = cells.index(x, cursor)
            places.append(i)
            cursor = i+1
    return (len(places), tuple(places), tuple(reversed(ends))), cursor


def simple_key(kind, cells, word):
    if kind == "runs" or len(set(cells)) < len(cells):
        return runs_key(cells, word)[0]
    # The lexicographic order of reversed boundary positions is colex.
    ends, total = [], 0
    for x in cells[:-1]:
        total += word.count(x)
        ends.append(total)
    return tuple(reversed(ends))


def conditional_key(kind, pairs, old, word):
    key, i, cursor = [], 0, 0
    for a, xs in groupby(old):
        j = i+sum(1 for _ in xs)
        block = word[i:j]
        if kind == "weighted":
            part, cursor = runs_key(pairs, tuple((a,b) for b in block), cursor)
        else:
            part = simple_key("auto", squeeze(b for u,b in pairs if u==a), block)
        key.append(part)
        i = j
    return tuple(key)


def assignments(s, n):
    return {tuple(s[i] for i in indices)
            for indices in combinations_with_replacement(range(len(s)), n)}


def book(words, key):
    order = {key(w): w for w in words}
    if len(order) != len(words):
        raise AssertionError("structural keys collided")
    m = len(words)
    return {"states": m, "bits": (m-1).bit_length() if m else 0,
            "rows": [[i, list(order[k]), i] for i,k in enumerate(sorted(order))]}


def ordinary(raw, n):
    s = squeeze(raw)
    words = assignments(s,n)
    for kind in ("auto","colex","runs"):
        if kind == "colex" and (not s or len(set(s)) != len(s)):
            continue
        if kind == "auto" and not s and n:
            continue
        yield {"kind":kind,"n":n,"pattern":raw}, book(words, lambda w: simple_key(kind,s,w))


def conditional(raw,n):
    pairs = squeeze(raw)
    fibers = defaultdict(set)
    for w in assignments(pairs,n):
        fibers[tuple(x for x,_ in w)].add(tuple(y for _,y in w))
    a = squeeze(x for x,_ in pairs)
    for old in sorted(fibers):
        for kind in ("weighted","anchors"):
            if kind == "anchors" and len(set(a)) != len(a):
                continue
            yield {"kind":kind,"pairs":raw,"old":old}, book(
                fibers[old], lambda w: conditional_key(kind,pairs,old,w))


def suite():
    for m in range(6):
        for p in patterns(m):
            for n in range(5):
                yield from ordinary(p,n)
    for m in range(5):
        for a,b in product(patterns(m), repeat=2):
            s = tuple(zip(a,b))
            if s != squeeze(s):
                continue
            for n in range(5):
                yield from conditional(s,n)
    # Noncanonical labels, adjacent duplicates, disconnected fibers, long runs.
    for n in (1,3,5):
        yield from ordinary((9,2,2,7,9,3),n)
        yield from ordinary((10,4,6,8),n)
        for s in (((9,4),(9,4),(1,0),(1,7),(9,0)),
                  ((5,4),(5,8),(5,4),(7,9),(7,8),(8,8)),
                  ((0,3),(0,7),(1,2),(0,2),(1,4),(1,2),(0,8))):
            yield from conditional(s,n)
    # Impossible old words are deliberately outside the public encoder domain.
    for s,x in [(((1,2),),(8,)), (((0,1),(1,0)),(1,0)), ((),(0,))]:
        yield {"kind":"weighted","pairs":s,"old":x}, book(set(),None)


def line(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":")) + "\n"


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--compare-lean", metavar="LEAN")
    p.add_argument("--trace", type=Path)
    args = p.parse_args()
    if args.trace and not args.compare_lean:
        p.error("--trace requires --compare-lean")
    cases = list(suite())
    if args.compare_lean:
        proc = subprocess.run([args.compare_lean, "--run", "independent/OrderedReplay.lean"],
                              cwd=ROOT,input="".join(line(data) for data,_ in cases),
                              text=True,capture_output=True)
        if proc.returncode or proc.stderr:
            raise SystemExit(proc.stderr or proc.stdout[:2000] or "Lean failed")
        observed = proc.stdout.splitlines()
        if len(observed) != len(cases):
            raise AssertionError((len(observed),len(cases),observed[:1]))
        for (data,expect),row in zip(cases,observed,strict=True):
            value = json.loads(row)
            if value != expect:
                raise AssertionError((data,expect,value))
    payload = "".join(line({"input":q,"output":v}) for q,v in cases).encode("ascii")
    if args.trace:
        with args.trace.open("xb") as f:
            f.write(payload)
    books, ranks = Counter(), Counter()
    for q,v in cases:
        books[q["kind"]] += 1
        ranks[q["kind"]] += v["states"]
    print(line({"books":books,"ranks":ranks,"cases":len(cases),"codes":sum(ranks.values()),
                "infeasible":sum(not v["states"] for q,v in cases),
                "trace_sha256":sha256(payload).hexdigest()}),end="")


if __name__ == "__main__":
    main()
