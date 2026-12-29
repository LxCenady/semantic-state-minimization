"""Exact two-scale exponents using finite tables and three integer matrices.

Run this file directly to cross-check the construction. No input or output
files are needed. The reference oracles are imported only by the checks.
"""
from fractions import Fraction
from itertools import product
from math import factorial
import json


def routes(delta):
    """Shortest routes for all reachable pairs, by increasing path length."""
    paths = {(p, p): () for p in delta}
    for _ in range(len(delta) - 1):
        prev = paths.copy()
        for p, destinations in delta.items():
            for a, u in enumerate(destinations):
                for t in delta:
                    if (u, t) in prev and (p, t) not in paths:
                        paths[p, t] = (a,) + prev[u, t]
        if len(prev) == len(paths):
            break
    return paths


def common(delta, depth):
    """The image-and-closure recurrence, with unreachable edges stuttering."""
    states = tuple(delta)
    block = set(product(states, repeat=2))
    for _ in range(min(depth, len(states) - 1)):
        images = {e for p, t in block for e in zip(delta[p], delta[t], strict=True)}
        move = {p: tuple(t if (p, t) in images else p for t in states) for p in states}
        nxt = set(routes(move))
        if nxt == block:
            break
        block = nxt
    return block


def residuals(delta, weights, d):
    pair = {x: tuple(zip(delta[x[0]], delta[x[1]], strict=True))
            for x in product(delta, repeat=2)}
    path = routes(pair)
    potentials = {}
    for x in pair:
        y = min(t for t in pair if (x, t) in path and (t, x) in path)
        score = [0] * d
        for a in path[y, x]:
            p, t = y
            for i in range(d):
                score[i] += weights[p][a][i] - weights[t][a][i]
            y = pair[y][a]
        assert y == x
        potentials[x] = score
    for x, out in pair.items():
        p, t = x
        for a, y in enumerate(out):
            if (y, x) in path:
                yield [potentials[x][i] + weights[p][a][i] - weights[t][a][i]
                       - potentials[y][i] for i in range(d)]


def rank(rows):
    """Rank of a rectangular integral matrix. Pivot tests use exact zero."""
    if not rows or not rows[0]:
        return 0
    n = len(rows[0])
    indices = tuple(product(range(len(rows)), range(n)))
    x = [list(map(Fraction, row)) for row in rows]
    bound = max(abs(y) for row in rows for y in row)
    den = Fraction(1)
    for k in range(n):
        pivot = next(((i, j) for i, j in indices if x[i][j]), None)
        if pivot is None:
            return k
        p, q = pivot
        den *= x[p][q]
        x = [[y - row[q] / x[p][q] * x[p][j] for j, y in enumerate(row)]
             for row in x]
        # The next matrix has k+1 pivots. Check the *unreduced* witness too.
        assert den.denominator == 1 and abs(den) <= factorial(k + 1) * bound**(k + 1)
        cap = factorial(k + 2) * bound**(k + 2)
        assert all(z.denominator == 1 and abs(z) <= cap
                   for row in x for y in row for z in (den * y,))
    return n


def exponents(nxt, weights, K):
    """States and letters indexed from zero. Rewards are vectors of integers."""
    q = len(nxt)
    if not q or K < 1 or len(weights) != q:
        raise ValueError("expected a nonempty machine and a positive order")
    s = len(nxt[0])
    d = len(weights[0][0]) if s and weights[0] else 0
    delta = dict(enumerate(nxt))
    for p in delta:
        if (len(nxt[p]) != s or len(weights[p]) != s or any(t not in delta for t in nxt[p])
                or any(len(v) != d or not all(isinstance(x, int) for x in v)
                       for v in weights[p])):
            raise ValueError("invalid deterministic transition or integer reward table")
    if len(routes(delta)) != q*q:
        raise ValueError("machine is not strongly connected")
    block = common(delta, K - 1)
    B, BY = [], []
    for p, t in sorted(block):
        for a in range(s):
            row = [0] * q
            row[p] += 1
            row[t] -= 1
            row[nxt[p][a]] -= 1
            row[nxt[t][a]] += 1
            B.append(row)
            BY.append(row + [weights[p][a][i] - weights[t][a][i] for i in range(d)])
    return rank(list(residuals(delta, weights, d))), rank(BY) - rank(B)


def check():
    from random import Random
    from filtration import filtration
    from sideinfo import Machine, context_product, dimensions

    random = Random(20261229)
    cases = orders = lifted = 0

    def compare(nxt, weights, oracle=False):
        nonlocal cases, orders, lifted
        machine = Machine(nxt, weights)
        h, dims = filtration(machine)
        cases += 1
        for K in (*range(1, len(nxt) + 1), 2**4096):
            got = exponents(nxt, weights, K)
            assert got == (h, dims[min(K, len(dims)) - 1])
            assert got == dimensions(machine, K)[:2]
            orders += 1
            if oracle and K <= 3:
                assert got[1] == context_product(machine, K)
                lifted += 1

    assert exponents([[]], [[]], 1) == (0, 0)
    try:
        exponents([[0], [1]], [[[0]], [[1]]], 1)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a disconnected machine")
    for q in range(1, 4):
        for flat in product(range(q), repeat=2*q):
            nxt = [flat[2*i:2*i+2] for i in range(q)]
            if len(routes(dict(enumerate(nxt)))) != q*q:
                continue
            weights = [[[random.randrange(-5, 6) for _ in range(2)]
                        for _ in range(2)] for _ in range(q)]
            compare(nxt, weights, q < 3 or cases % 23 == 0)
    # A nonzero dimension may occur only before the partition stabilizes.
    compare([[0, 1], [0, 1]], [[[0], [0]], [[0], [1]]], True)
    compare([[1], [0]], [[[]], [[]]], True)
    for q in (2, 3, 4, 5):
        nxt = [[(p + 1) % q, p, random.randrange(q)] for p in range(q)]
        weights = [[[random.randrange(-2**160, 2**160) for _ in range(4)]
                    for _ in range(3)] for _ in range(q)]
        compare(nxt, weights)
    print(json.dumps(dict(machines=cases, orders=orders, lifted=lifted),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    check()
