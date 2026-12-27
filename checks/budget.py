"""Exact flat dictionaries over explicitly listed rows. Pure Python 3.12.

Every row is a tuple of integers. Rows may repeat. A word cannot cross rows.
An always-available letter is free, or omitting a letter earns the specified
fraction of one unit. In the latter case all rows still have to parse.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations


def words(rows):
    return {w[i:j] for w in rows for i in range(len(w))
            for j in range(i+2, len(w)+1)}


def symbols(rows):
    return {(x,) for w in rows for x in w}


def refs(w, dictionary):
    unreachable = len(w) + 1
    dp = [0] + [unreachable] * len(w)
    for i in range(len(w)):
        if dp[i] == unreachable:
            continue
        for j in range(i+1, len(w)+1):
            if w[i:j] in dictionary:
                dp[j] = min(dp[j], dp[i]+1)
    return None if dp[-1] == unreachable else dp[-1]


def savings(rows, dictionary):
    gain = 0
    for row in rows:
        q = refs(row, dictionary)
        if q is None:
            return None
        gain += len(row) - q
    return gain


@dataclass(frozen=True)
class Instance:
    rows: tuple
    blocks: tuple
    middle: tuple
    cost: str
    rebate: Fraction
    cap: Fraction
    goal: int
    scale: int
    center_freq: int
    h: int
    edges: tuple


def instance(n, edges, h, cost="length", rebate=0):
    """Reduction with no repeated rows or within-row repetition.

    cost is 'length' or 'count'. rebate>0 is only for the length model.
    The graph is simple. The target parameter h is the independent set size.
    """
    edges = tuple(sorted(edges))
    assert 1 <= h <= n and len(set(edges)) == len(edges)
    assert all(0 <= i < j < n for i, j in edges)
    rebate = Fraction(rebate)
    assert cost in ("length", "count") and 0 <= rebate <= 1
    assert cost == "length" or not rebate
    y, x, z = 2*n, 2*n+1, 2*n+2
    a, b = range(n), range(2*n+3, 3*n+3)
    c, d = range(3*n+3, 4*n+3), range(n, 2*n)
    R = n+4
    freq = Counter()
    rows = []
    marker = 4*n+3

    def pad(word, times):
        nonlocal marker
        assert times >= 0
        for _ in range(times):
            rows.extend((word + (marker,), (marker,)))
            marker += 1

    for i, j in edges:
        rows.append((a[i], x, b[j]))
        freq[a[i], x] += 1
        freq[x, b[j]] += 1

    blocks = []
    if rebate:
        middle = ()
        rows.append((x,))
        for i in range(n):
            group = ((a[i], x), (a[i], b[i]), (x, b[i]))
            blocks.append(group)
            for word in group:
                rows.append(word)
                pad(word, R-1-freq[word])
        cap = (6-2*rebate)*h
        goal = 3*R*h
        center_freq = 0
    else:
        middle = ((x, z), (y, z), (y, x))
        M = R+4*h+6
        for word in middle:
            pad(word, M)
        for i in range(n):
            group = ((a[i], x), (z, c[i]), (d[i], y), (x, b[i]))
            blocks.append(group)
            for w, v in zip(group, group[1:]):
                rows.append(tuple(sorted(w+v)))
            for word in group:
                pad(word, R-freq[word])
        # Explicit singleton rows also force the same base if encoded physically.
        rows.extend((i,) for i in range(4*n+3))
        center_freq = M+n
        cap = (4*h+3)*(1 if cost == "count" else 2)
        goal = 3*center_freq+(4*R+3)*h

    assert len(rows) == len(set(rows))
    assert all(all(i < j for i, j in zip(w, w[1:])) for w in rows)
    got = Counter(w[i:j] for w in rows for i in range(len(w))
                  for j in range(i+2, len(w)+1))
    for w in middle:
        assert got.pop(w) == center_freq
    for group in blocks:
        for j, word in enumerate(group):
            assert got.pop(word) == R + (0 if rebate else 1+int(j in (1, 2)))
    assert max(got.values(), default=0) <= 1
    return Instance(tuple(rows), tuple(blocks), middle, cost, rebate, Fraction(cap),
                    goal, R, center_freq, h, edges)


def independent(n, edges, h):
    return next((v for v in combinations(range(n), h)
                 if not any(i in v and j in v for i, j in edges)), None)


def witness(ins, chosen):
    selected = set(ins.middle)
    singles = symbols(ins.rows)
    for i in chosen:
        group = ins.blocks[i]
        selected.update(group)
        if ins.rebate:
            a, b = group[1]
            singles.difference_update(((a,), (b,)))
    return singles | selected


def price(ins, dictionary):
    fee = sum((1 if ins.cost == "count" else len(w))
              for w in dictionary if len(w) >= 2)
    return fee - ins.rebate * len(symbols(ins.rows) - dictionary)


def forced_short(rows, budget, cost="length", trace=None):
    """Exact FPT for maximum row length 3, all letters free.

    Branch only among the best residual bigrams and trigrams. Costs are
    charged per distinct nontrivial word. Returns savings and chosen words.
    """
    assert cost in ("count", "length") and budget >= 0
    assert all(len(w) <= 3 for w in rows)
    table = Counter(rows)
    candidates = sorted(words(rows))
    pairs = [w for w in candidates if len(w) == 2]
    triples = [w for w in candidates if len(w) == 3]
    pc, tc = (2, 3) if cost == "length" else (1, 1)

    @lru_cache(None)
    def visit(fixed, a, b):
        hit = 0
        marginal = Counter()
        for w, count in table.items():
            if len(w) <= 1:
                continue
            opts = {w[i:i+2] for i in range(len(w)-1)}
            value = 2 if len(w) == 3 and w in fixed else int(bool(fixed & opts))
            hit += value*count
            if not value:
                for u in opts:
                    marginal[u] += count
            if len(w) == 3 and value != 2:
                marginal[w] += (2-value)*count
        if a+b == 0:
            return hit, tuple(sorted(fixed))
        choices = []
        for group, take, limit in ((pairs, a, 5*a+2*b), (triples, b, b)):
            if take:
                available = (w for w in group if w not in fixed)
                choices.extend(sorted(available, key=lambda w: (-marginal[w],w))[:limit])
        return max(visit(fixed | {u}, a-int(len(u)==2), b-int(len(u)==3))
                   for u in choices)

    results = []
    # For fixed number of triples, filling available pair slots cannot hurt.
    for b in range(min(len(triples),budget//tc)+1):
        a = min(len(pairs), (budget-b*tc)//pc)
        results.append(visit(frozenset(), a, b))
    if trace is not None:
        trace.update(visits=visit.cache_info().currsize, hits=visit.cache_info().hits)
    return max(results)


def reclaimed_short(rows, budget, rebate=1, trace=None):
    """Exact FPT for rows of length <=2 with optional singleton refunds.

    No repeats inside a row. The transition from graph edges to dictionary
    entries is one-to-one. Only low degree endpoints can couple decisions.
    """
    assert all(len(row) <= 2 and len(set(row)) == len(row) for row in rows)
    budget, rebate = Fraction(budget), Fraction(rebate)
    assert budget >= 0 and 0 <= rebate <= 1
    forced = {row[0] for row in rows if len(row) == 1}
    weight = Counter(row for row in rows if len(row) == 2)
    adj = defaultdict(set)
    for word in weight:
        for v in word:
            if v not in forced:
                adj[v].add(word)

    # Each isolated two-refund edge costs 2-2*rebate, possibly zero.
    isolated = sorted((e for e in weight if all(len(adj[v]) == 1 for v in e)),
                      key=lambda e: (-weight[e],e))
    other = set(weight).difference(isolated)
    unit = 2-2*rebate
    r = min(len(other), int(2*budget))
    neighbors = {e: set().union(*(adj[v] for v in e if len(adj[v]) <= r)) - {e}
                 for e in other}
    seen = set()
    todo = [frozenset([e]) for e in other] if r else []
    groups = defaultdict(list)
    incidences = Counter()
    while todo:
        s = todo.pop()
        if s in seen:
            continue
        seen.add(s)
        ends = {v for e in s for v in e if v not in forced}
        charge = 2*len(s) - rebate*sum(adj[v] <= s for v in ends)
        if charge <= budget:
            gain = sum(weight[e] for e in s)
            groups[charge].append((gain,tuple(sorted(s))))
            incidences.update(s)
        if len(s) < r:
            boundary = set().union(*(neighbors[e] for e in s)) - s
            todo.extend(s | {e} for e in boundary)
    H = max(incidences.values(), default=0)
    keep = [(c,g,es) for c,group in sorted(groups.items())
            for g,es in sorted(group,reverse=True)[:r*H+1]]
    prefix = [0]
    for e in isolated:
        prefix.append(prefix[-1]+weight[e])

    def search(i, left, used, gain):
        count = len(isolated) if not unit else min(len(isolated),int(left//unit))
        result = (gain+prefix[count], tuple(sorted(used))+tuple(isolated[:count]))
        for j in range(i,len(keep)):
            c,g,es = keep[j]
            if c <= left and not used.intersection(es):
                result = max(result,search(j+1,left-c,used.union(es),gain+g))
        return result

    if trace is not None:
        trace.update(components=len(seen),kept=len(keep),isolated=len(isolated))
    return search(0,budget,set(),0)
