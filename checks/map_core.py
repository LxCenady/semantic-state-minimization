"""Compare families of online rational counters for explicit partial tables.

A blank (None) disables the row on that letter. A specified zero does not.
This checks a universal implication over maps, not a search for a best map.
No Presburger compiler or numerical rank tolerance is involved.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from ranks import dot, echelon, integer_ray


def normalized(n, table):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer width")
    out = []
    for row in table:
        if len(row) != n or any(type(x) not in (int, Q) and x is not None for x in row):
            raise ValueError("expected one integer, Fraction or None per column")
        out.append(tuple(row))
    return tuple(out)


def domain(row):
    return tuple(i for i, v in enumerate(row) if v is not None)


def evaluate(row, v):
    if any(x is None and a for x, a in zip(row, v, strict=True)):
        raise ValueError("row does not apply on this support")
    return sum(x*a for x, a in zip(row, v, strict=True) if x is not None)


def good(table, v):
    for row in table:
        if all(not a or x is not None for x, a in zip(row, v, strict=True)):
            if evaluate(row, v):
                return False
    return True


def kernel(n, table, face):
    """H(face) in ambient coordinates, spanning vectors scaled to integers."""
    rows = [tuple(row[i] for i in face) for row in table
            if all(row[i] is not None for i in face)]
    a, pivots = echelon(rows, len(face))
    pivot_set = set(pivots)
    out = []
    for j, column in enumerate(face):
        if j in pivot_set:
            continue
        v = [0]*n
        v[column] = 1
        for r, p in enumerate(pivots):
            v[face[p]] = -a[r][j]
        out.append(integer_ray(v))
    return tuple(out)


def shrink(n, table, face):
    """At most n strict decreases. The final kernel is the map envelope."""
    trace = [tuple(face)]
    while True:
        basis = kernel(n, table, trace[-1])
        next_face = tuple(i for i in trace[-1] if any(v[i] for v in basis))
        if next_face == trace[-1]:
            return trace, basis
        trace.append(next_face)


def line_witness(n, face, basis, row):
    """Combine basis vectors without cancellations, also avoiding the target hyperplane."""
    def lifted(v):
        return tuple(v[i] for i in face)+(evaluate(row, v),)
    v = (0,)*n
    for b in basis:
        # Avoid at most |face| + 1 forbidden positive multipliers.
        banned = {-Q(x, y) for x, y in zip(lifted(v), lifted(b), strict=True) if y}
        c = next(t for t in range(1, len(face)+3) if t not in banned)
        v = tuple(x+c*y for x, y in zip(v, b, strict=True))
    if not all(lifted(v)):
        raise ArithmeticError("no separating line constructed")
    return integer_ray(v)


def counter(v):
    """Square map with kernel Qv. The pivot row is identically zero."""
    p = next(i for i, x in enumerate(v) if x)
    return [tuple(v[p]*(j == i) - v[i]*(j == p) for j in range(len(v)))
            for i in range(len(v))]


def compare(n, source, target, *, faces=False):
    """Does every source-admissible counter also work for target?

    With faces=True test the stronger pointwise inclusion H_source <= H_target.
    A negative face test alone is not a counterexample to map transfer.
    """
    source, target = normalized(n, source), normalized(n, target)
    cache = {}
    report = dict(semantics="faces" if faces else "maps", transfers=True, checks=[])
    for i, row in enumerate(target):
        face = domain(row)
        if face not in cache:
            if faces:
                trace, basis = [face], kernel(n, source, face)
            else:
                trace, basis = shrink(n, source, face)
            cache[face] = trace, basis
            report["checks"].append(dict(trace=trace, dimension=len(basis)))
        trace, basis = cache[face]
        w = next((v for v in basis if evaluate(row, v)), None)
        if w is None:
            continue
        if not faces:
            w = line_witness(n, trace[-1], basis, row)
            if not good(source, w) or good(target, w):
                raise ArithmeticError("invalid counterexample")
            report["counter"] = counter(w)
        report.update(transfers=False, target_row=i, direction=w,
                      domain=face, score=str(evaluate(row, w)))
        break
    return report


def reduce_rows(n, table, *, faces=False):
    """Deletion-minimal subset of the input rows, in input order. Not global minimization."""
    table = normalized(n, table)
    kept = list(range(len(table)))
    for i in reversed(range(len(table))):
        trial = [table[j] for j in kept if j != i]
        if compare(n, trial, [table[i]], faces=faces)["transfers"]:
            kept.remove(i)
    return tuple(kept)


def parse_table(rows):
    if not isinstance(rows, list) or not all(isinstance(row, list) for row in rows):
        raise ValueError("expected an array of arrays")
    return tuple(tuple(Q(v) if type(v) is str else v for v in row) for row in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="JSON object with n, source and target")
    parser.add_argument("--faces", action="store_true", help="stronger hidden-space inclusion")
    parser.add_argument("--both", action="store_true", help="also test the reverse implication")
    args = parser.parse_args()
    spec = json.loads(args.file.read_text(encoding="utf-8"))
    n, a, b = spec["n"], parse_table(spec["source"]), parse_table(spec["target"])
    out = {"forward": compare(n, a, b, faces=args.faces)}
    if args.both:
        out["reverse"] = compare(n, b, a, faces=args.faces)
        out["equivalent"] = out["forward"]["transfers"] and out["reverse"]["transfers"]
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
