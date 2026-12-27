"""Query joint counts without row keys and evaluate any low-budget dictionary."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
import random

from budget import refs, savings, symbols


class Oracle:
    """The algorithms see only the presence/absence count method."""
    def __init__(self, rows):
        assert all(tuple(sorted(set(w))) == w for w in rows)
        self._rows = tuple(map(frozenset,rows))
        self.max_width = self.queries = 0

    def count(self, present=(), absent=()):
        p,n = frozenset(present),frozenset(absent)
        self.max_width = max(self.max_width,len(p|n))
        self.queries += 1
        return sum(p<=s and not n.intersection(s) for s in self._rows)


def sparse(alphabet, query):
    """Peel off a row by halving the remaining mass, using one more bit per split."""
    found = Counter()
    remaining = query()
    while remaining:
        p,n = set(),set()
        weight = remaining
        while True:
            ones = set(p)
            for x in alphabet:
                if x in p or x in n:
                    continue
                conj = p | {x}
                c = query(conj,n)-sum(v for w,v in found.items()
                                      if conj.issubset(w) and not n.intersection(w))
                if 0 < c < weight:
                    if 2*c <= weight:
                        p.add(x)
                        weight = c
                    else:
                        n.add(x)
                        weight -= c
                    break
                if c:
                    assert c == weight
                    ones.add(x)
            else:
                break
        found[tuple(sorted(ones))] += weight
        remaining -= weight
    return found


def width(B,d):
    assert B>=2 and d>=1
    return 2 + (B-1)*(d-1)


def successors(alphabet, query, d):
    result = {}
    for i,x in enumerate(alphabet):
        out = []
        for y in alphabet[i+1:]:
            if len(out) == d:
                break
            if query((x,y),out):
                out.append(y)
        result[x] = tuple(out)
    return result


def factor(w, graph, query, left=None, right=None):
    # A substituted endpoint is known to imply the corresponding original.
    assert len(w)>=2
    yes = {w[0] if left is None else left, w[-1] if right is None else right}
    no = set()
    for x,y in zip(w,w[1:]):
        out = graph[x]
        if y not in out:
            return 0
        no.update(v for v in out if v<y)
        # The last endpoint is already required. If an internal y is last
        # among x's successors, the final endpoint forces this next step.
        if y != w[-1] and y != out[-1]:
            yes.add(y)
    return query(yes,no)


def profile(alphabet, query, graph, dictionary):
    """Return the exact gain, or None if some row is impossible to segment.

    alphabet is the list of active letters. dictionary covers this alphabet
    and every entry is strictly increasing. These are representation checks.
    """
    assert all(w and tuple(sorted(set(w))) == w for w in dictionary)
    multiplicity = Counter(x for w in dictionary for x in w)
    if set(multiplicity) != set(alphabet):
        return None
    copied = tuple(x for x in alphabet if multiplicity[x]>=2)
    anchors = []
    free = set()
    calls = 0
    total = sum(query((x,)) for x in alphabet)
    for w in sorted(dictionary):
        unique = [x for x in w if multiplicity[x]==1]
        if not unique:
            free.add(w)
            continue
        a = unique[0]
        count = query((a,))
        # Each unique symbol forces this entry. It is enough to test the row
        # of one representative and compare the counts for all unique ones.
        if any(query((a,x))!=count for x in w):
            return None
        if any(query((x,))!=count for x in unique):
            return None
        if any(query((a,x)) for x in alphabet if w[0]<x<w[-1] and x not in w):
            return None
        if any(query((a,b)) for b,v in anchors if set(w).intersection(v)):
            return None
        anchors.append((a,set(w)))
        calls += count
    # Turn residual factor counts into counts of whole uncovered runs.
    whole = Counter()
    for size in range(1,len(copied)+1):
        for w in combinations(copied,size):
            if size == 1:
                x = w[0]
                value = query((x,))-sum(query((a,)) for a,v in anchors if x in v)
            else:
                left = [a for a,v in anchors if a<w[0] and w[0] in v]
                right = [a for a,v in anchors if a>w[-1] and w[-1] in v]
                value = sum((-1)**int(l is not None)*(-1)**int(r is not None)
                            *factor(w,graph,query,l,r)
                            for l,r in product([None]+left,[None]+right))
            assert value>=0
            whole[w] += value
            if size>=2:
                whole[w[:-1]] -= value
                whole[w[1:]] -= value
            if size>=3:
                whole[w[1:-1]] += value
    for w,num in whole.items():
        assert num>=0
        if num:
            z = refs(w,free)
            if z is None:
                return None
            calls += z*num
    return total-calls


def direct_edges(alphabet,rows):
    g = {x:set() for x in alphabet}
    for w in rows:
        for x,y in zip(w,w[1:]):
            g[x].add(y)
    return {a:tuple(sorted(out)) for a,out in g.items()}


def masked(B,d,q,start=0):
    """Generate two parity classes with one independent bit per variable group."""
    assert 2 <= q <= width(B,d)
    extra = q-2
    current = start
    target = []
    choices = []
    groups = []

    def add(values):
        nonlocal current
        choices.append(values)
        labels = set(values[0]+values[1])
        groups.append(labels)
        current += len(labels)

    target.append(current)
    add(((current,), (current+1,)))
    for j in range(1,B):
        count = min(d-1,extra)
        extra -= count
        last = j==B-1
        for _ in range(count if last else max(0,count-1)):
            add(((),(current,)))
        target.append(current)
        if last:
            add(((current,), ()))
        elif count:
            add(((current,), (current+1,)))
        else:
            choices.append(((current,),))
            current += 1
    families = ([],[])
    for bits in product(*(range(len(opts)) for opts in choices)):
        row = sum((opts[i] for opts,i in zip(choices,bits,strict=True)),())
        families[sum(bits)%2].append(row)
    assert len(groups)==q and tuple(target) in families[0]
    return families, tuple(target), groups, current


def optimal_flip(B,d):
    q = width(B,d)
    fam, u, _, n = masked(B,d,q)
    other, v, _, n = masked(B,d,q,n)
    variable = [fam[0]+other[1],fam[1]+other[0]]
    common = []
    # Protect each payload letter with B+1 fresh forced prefixes.
    marker = -1
    for x in range(n):
        for _ in range(B+1):
            common.extend([(marker,), (marker,x)])
            marker -= 1
    H = max(sum(map(len,w)) for w in variable) + sum(map(len,common))
    M = H+B+1
    for w in (u,v):
        for _ in range(M):
            common.extend([(marker,), (marker,)+w])
            marker -= 1
    return u, v, [w+common for w in variable], M


def each_subseq(U):
    return [s for i in range(1,len(U)+1) for s in combinations(U,i)]


def enumerate_vocab(all_words,U,cap):
    def go(index,budget,chosen,missing):
        if not missing:
            yield chosen
        for j in range(index,len(all_words)):
            w = all_words[j]
            if len(w)>budget:
                break
            rem = missing.difference(w)
            if len(rem) <= budget-len(w):
                yield from go(j+1,budget-len(w),chosen | {w},rem)
    yield from go(0,cap,set(),set(U))


def audit_dicts():
    comparisons = feasible = families = 0
    rng = random.Random(7919)
    for n in range(1,5):
        U = tuple(range(n))
        V = each_subseq(U)
        candidates = list(enumerate_vocab(V,U,2*n))
        if n<=3:
            subsets = range(1,1<<len(V))
        else:
            subsets = [rng.randrange(1,1<<len(V)) for _ in range(64)]
        for mask in subsets:
            rows = [w for j,w in enumerate(V) if mask>>j&1]
            if len(symbols(rows))<n:
                continue
            if n==4:
                rows.extend(rows[::3])
            families += 1
            truth = direct_edges(U,rows)
            d = max(1,max(map(len,truth.values())))
            source = Oracle(rows)
            @lru_cache(None)
            def cached(p,n):
                return source.count(p,n)
            def ask(p=(),a=()):
                return cached(frozenset(p),frozenset(a))
            g = successors(U,ask,d)
            assert g == truth and source.max_width<=d+1
            for D in candidates:
                B = max(2,sum(map(len,D))-n)
                seen = [0]
                def probe(p=(),a=()):
                    seen[0] = max(seen[0],len(set(p)|set(a)))
                    return ask(p,a)
                got = profile(U,probe,g,D)
                expected = savings(rows,D)
                assert got == expected,(rows,D,got,expected)
                assert seen[0] <= width(B,d)
                feasible += int(got is not None)
                comparisons += 1
    return dict(families=families, seed=7919, comparisons=comparisons,
                feasible=feasible, infeasible=comparisons-feasible)


def audit_data():
    pairs = vanish = sparse_checks = 0
    for B in range(2,8):
        for d in range(1,6):
            for q in range(2,min(10,width(B,d))+1):
                fam,target,groups,n = masked(B,d,q)
                U = tuple(range(n))
                for group in groups:
                    def projected(rows):
                        return Counter(tuple(x for x in w if x not in group) for w in rows)
                    assert projected(fam[0]) == projected(fam[1])
                    vanish += 1
                for side,rows in enumerate(fam):
                    assert len(rows) == 2**(q-1) == len(set(rows))
                    edges = direct_edges(U,rows)
                    assert max(map(len,edges.values())) <= d
                    source = Oracle(rows)
                    g = successors(U,source.count,d)
                    assert g == edges
                    assert factor(target,g,source.count) == 1-side
                    assert source.max_width <= width(B,d)
                pairs += 1
    rng = random.Random(9241)
    for _ in range(180):
        U = tuple(range(rng.randint(1,12)))
        rows = [tuple(x for x in U if rng.randrange(2)) for _ in range(rng.randint(1,40))]
        if rng.randrange(2):
            rows.extend(rows[::2])
        src = Oracle(rows)
        assert sparse(U,src.count) == Counter(rows)
        assert src.max_width<=len(rows).bit_length()
        sparse_checks += 1
    return dict(parity_pairs=pairs, omitted_groups=vanish, sparse_samples=sparse_checks,
                seed=9241)


def audit_opt():
    results = []
    for B,d in ((2,1),(2,3),(3,1),(3,2),(3,3),(4,2),(5,2)):
        u,v,pair,M = optimal_flip(B,d)
        result = dict(B=B,d=d,width=width(B,d),heavy=M)
        for i,rows in enumerate(pair):
            assert len(rows)==len(set(rows))
            base = symbols(rows)
            assert max(map(len,direct_edges(tuple(x for x, in base),rows).values())) == d
            gains = [savings(rows,base | {w}) for w in (u,v)]
            assert gains[i] == (M+1)*(B-1) and gains[1-i] == M*(B-1)
            result["side"+str(i)] = gains
        results.append(result)
    return results


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(dictionaries=audit_dicts(), data=audit_data(),
                          flip=audit_opt()),indent=2))
