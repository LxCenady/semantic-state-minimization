"""Independent all-face oracle for implications between fixed-map families."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import comb
from random import Random

from map_core import compare, reduce_rows


def require(b, why):
    if not b:
        raise AssertionError(why)


def rank(rows):
    # Incremental elimination, no kernel construction or support pruning.
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for j in range(len(row)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [x/v[j] for x in v]
                break
            v = [x-v[j]*y for x, y in zip(v, pivots[j], strict=True)]
    return len(pivots)


def active(table, s):
    return [tuple(row[i] for i in s) for row in table if all(row[i] is not None for i in s)]


def oracle(n, a, b):
    maps = faces = True
    for t in range(1, n+1):
        for s in combinations(range(n), t):
            u = active(a, s)
            r = rank(u)
            if r == rank(u+active(b, s)):
                continue
            faces = False
            # A kernel contains a full-support rational line iff no column
            # deletion lowers rank. Test this separately on every face.
            if all(rank([row[:j]+row[j+1:] for row in u]) == r for j in range(t)):
                maps = False
                return maps, faces
    return maps, faces


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def certify(n, a, b, r):
    v = r["direction"]
    counter = r["counter"]
    require(len(v) == n and any(v) and len(counter) == n, r)
    require(rank(counter) == n-1 and all(dot(x, v) == 0 for x in counter), r)
    s = tuple(i for i, x in enumerate(v) if x)
    vals = [v[i] for i in s]
    require(all(dot(row, vals) == 0 for row in active(a, s)), r)
    target = b[r["target_row"]]
    require(all(target[i] is not None for i in s), r)
    score = dot([target[i] for i in s], vals)
    require(score and score == Q(r["score"]), r)


def verify(n, a, b, stats):
    m, f = oracle(n, a, b)
    actual = compare(n, a, b)
    strict = compare(n, a, b, faces=True)
    require((actual["transfers"], strict["transfers"]) == (m, f), (a, b, m, f, actual, strict))
    if not m:
        certify(n, a, b, actual)
    stats["pairs"] += 1
    stats["transfers"] += m
    stats["faces"] += f
    stats["certificates"] += not m
    stats["strict_gap"] += m and not f


def family(n, k):
    # Small supports expose all counts. Above k only the first survives.
    rows = []
    for s in combinations(range(n), k):
        for i in s[1:]:
            rows.append(tuple(int(j == i) if j in s else None for j in range(n)))
    for i in range(n-k+1):
        rows.append((None,)*i+(1,)+(0,)*(n-i-1))
    return tuple(rows)


def run():
    stats = dict(pairs=0, transfers=0, faces=0, certificates=0, strict_gap=0)
    for n in (0, 1, 2):
        rows = list(product((None, 0, 1), repeat=n))
        tables = [t for m in range(3) for t in combinations(rows, m)]
        for a, b in product(tables, repeat=2):
            verify(n, a, b, stats)
    stats["exhaustive_pairs"] = stats["pairs"]
    rng = Random(7091)
    def sample(n):
        return tuple(tuple(rng.choice((None, None, -3, 0, 1, Q(1, 3), Q(-5, 2)))
                           for _ in range(n)) for _ in range(rng.randrange(7)))
    for n in (3, 4, 5, 6):
        for _ in range(80):
            a, b = sample(n), sample(n)
            verify(n, a, b, stats)
            if _ < 8:
                for strong in (False, True):
                    ids = reduce_rows(n, a, faces=strong)
                    keep = tuple(a[j] for j in ids)
                    require(oracle(n, keep, a)[int(strong)], (a, ids))
                    for i in range(len(keep)):
                        smaller = keep[:i]+keep[i+1:]
                        require(not oracle(n, smaller, a)[int(strong)], (a, ids, i))
    stats["table_examples"] = []
    for n in range(3, 10):
        k = (n+1)//2
        table = family(n, k)
        ident = tuple(tuple(int(j == i) for j in range(n)) for i in range(n))
        require(len(table) == (k-1)*comb(n, k)+n-k+1, (n, k))
        ok = compare(n, table, ident)
        require(ok["transfers"] and compare(n, ident, table)["transfers"], n)
        require(not compare(n, table, ident, faces=True)["transfers"], n)
        stats["table_examples"].append(dict(n=n, k=k, rows=len(table),
                                               strict_steps=len(ok["checks"][0]["trace"])-1))
    n = 48
    chain = tuple((None,)*i+(1,)+(0,)*(n-i-1) for i in range(n))
    out = compare(n, chain, [(1,)*n])
    require(out["transfers"] and len(out["checks"][0]["trace"]) == n+1, out)
    stats["long_chain_steps"] = n
    stats["long_chain_faces_avoided"] = (1 << n)-(n+1)
    return stats


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
