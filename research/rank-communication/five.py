"""F4: exact finite checks and a compiler restricted to interval states. Python 3.10+."""
from itertools import permutations, product
from math import comb, factorial
import json


def bits(n):
    if n < 1:
        raise ValueError("expected a positive count")
    return (n - 1).bit_length()


def compile_intervals(n, installed, cuts=None, boundaries=None):
    """Return a minimum reply width and a feasible partition, with both endpoints."""
    if n < 0 or installed < 0:
        raise ValueError("negative size or budget")
    cuts = set(range(n + 1) if cuts is None else cuts)
    points = sorted(set(range(n + 1) if boundaries is None else boundaries))
    if not points or points[0] != 0 or points[-1] != n or any(t < 0 or t > n for t in cuts):
        raise ValueError("invalid boundaries or cuts")
    weights = {(a, b): max((bits(comb(b-a, t-a)) for t in cuts if a < t < b), default=0)
               for b in points for a in points if a < b}
    fac = [factorial(i) for i in range(n + 1)]

    def solve(reply):
        score, parent = {0: 1}, {}
        for j, b in enumerate(points[1:], 1):
            score[b], parent[b] = max(((score[a] * fac[b-a], a) for a in points[:j]
                                       if weights[a, b] <= reply), default=(0, None))
        if (score[n] << installed) < fac[n]:
            return None
        path = [n]
        while path[-1]:
            path.append(parent[path[-1]])
        return tuple(reversed(path))

    lo, hi = -1, n
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if solve(mid) is None:
            lo = mid
        else:
            hi = mid
    return hi, solve(hi)


def width(orders, encoder, cuts):
    """Group all possible answers by exactly what the receiver can see."""
    seen = {}
    for order in orders:
        state = encoder(order)
        for t in cuts:
            seen.setdefault((state, t), set()).add(frozenset(order[:t]))
    return max(bits(len(x)) for x in seen.values())


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    orders = list(permutations(range(5)))
    def pairs(order):
        return frozenset(order[:2]), frozenset(order[2:4]), order[4]

    installed = len({pairs(order) for order in orders})
    all_cuts = range(6)
    assert installed == 30 and bits(installed) == 5
    once = width(orders, pairs, all_cuts)
    known = width(orders, pairs, [2])
    assert (known, once) == (0, 1)
    assert len(orders) > 2**5  # No silent code, since all answers determine the ranking.
    assert bits(len(orders)) - 5 == 2
    def common_label(order, labels):
        return tuple(labels[order.index(item)] for item in range(5))
    separate = min(width(orders, lambda a: common_label(a, f), all_cuts)
                   for f in product(range(2), repeat=5))
    assert separate == 2
    optimum, path = compile_intervals(5, 5)
    assert optimum == 1 and compile_intervals(5, 5, [2])[0] == 0

    # An independent enumeration of all partitions into consecutive rank blocks.
    tests = 0
    for n in range(1, 9):
        rows = []
        for mask in range(1 << (n-1)):
            p = (0,) + tuple(i for i in range(1, n) if mask & (1 << (i-1))) + (n,)
            w = [b-a for a, b in zip(p, p[1:])]
            count = factorial(n)
            for k in w:
                count //= factorial(k)
            rows.append((bits(count), max(bits(comb(k, k//2)) for k in w)))
        for s in range(bits(factorial(n)) + 1):
            b, _ = compile_intervals(n, s)
            assert b == min(v for u, v in rows if u <= s)
            tests += 1
    print(json.dumps({"rankings": len(orders), "installed_bits": 5, "pair_states": installed,
                      "known_cut_2": known, "after_cut": once, "before_cut": bits(len(orders))-5,
                      "common_binary_labels": separate, "interval_witness": path,
                      "interval_optimum": optimum, "interval_checks": tests}, indent=2))


if __name__ == "__main__":
    main()
