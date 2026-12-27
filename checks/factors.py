"""Exact evaluation from a histogram of contiguous factors in ordered rows."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction
from functools import lru_cache
import json
import random

from budget import refs, savings, symbols
from marginals import (each_subseq, enumerate_vocab, direct_edges, Oracle,
                       profile, successors, width)


def histogram(rows, cutoff):
    return Counter(row[i:j] for row in rows for i in range(len(row))
                   for j in range(i+1,min(len(row),i+cutoff)+1))


def length_limit(budget, rho):
    assert budget>=2 and 0<=rho<=1
    return int(budget+2*rho)


def evaluate(U, query, D):
    """No row ids. The query argument returns a count for one substring."""
    assert all(t and t==tuple(sorted(set(t))) for t in D)
    times = Counter(x for t in D for x in t)
    if set(times)!=set(U):
        return None
    copies = tuple(x for x in U if times[x]>1)
    plain = set()
    # A boundary letter has exactly one occurrence in a nontrivial entry.
    # A unique letter with just a singleton entry is a separator.
    left, right = {}, {}
    calls = 0
    for word in D:
        anchors = [i for i,x in enumerate(word) if times[x]==1]
        if not anchors:
            plain.add(word)
            continue
        calls += query((word[anchors[0]],))
        if len(word)==1:
            continue
        for p,i in enumerate(anchors):
            j = anchors[p-1] if p>0 else -1
            k = anchors[p+1] if p+1<len(anchors) else len(word)
            left[word[i]] = (None if j<0 else word[j],word[j+1:i])
            right[word[i]] = (None if k==len(word) else word[k],word[i+1:k])

    def count(w):
        if any(x>=y for x,y in zip(w,w[1:])):
            return 0
        return query(w)

    # An absent boundary stands for a row boundary or a separator.
    active = tuple(sorted(set(copies) | set(left)))
    options = [None]+sorted(left)
    for size in range(len(copies)+1):
        for run in combinations(copies,size):
            for a,b in product(options,repeat=2):
                if a is None and b is None and not run:
                    continue
                piece = (() if a is None else (a,))+run+(() if b is None else (b,))
                mass = count(piece)
                if not mass:
                    continue
                if a is None:
                    mass -= sum(count((x,)+piece) for x in active)
                if b is None:
                    mass -= sum(count(piece+(y,)) for y in active)
                if a is None and b is None:
                    mass += sum(count((x,)+piece+(y,)) for x,y in product(active,repeat=2))
                assert mass >= 0
                if not mass:
                    continue
                nxt, prefix = right.get(a,(None,()))
                prev, suffix = left.get(b,(None,()))
                if nxt is not None or prev is not None:
                    if (a is None or b is None or nxt!=b or prev!=a
                            or prefix!=run or suffix!=run):
                        return None
                    continue
                end = len(run)-len(suffix)
                if end<len(prefix) or run[:len(prefix)]!=prefix or run[end:]!=suffix:
                    return None
                q = refs(run[len(prefix):end],plain)
                if q is None:
                    return None
                calls += mass*q
    return sum(query((x,)) for x in U)-calls


def audit():
    rng = random.Random(7919)
    cases = valid = reached = joint_reached = 0
    paired = Counter()
    for n in range(1,5):
        U = tuple(range(n))
        V = each_subseq(U)
        vocab = list(enumerate_vocab(V,U,2*n))
        if n<=3:
            subsets = range(1,1<<len(V))
        else:
            subsets = [rng.randrange(1,1<<len(V)) for _ in range(64)]
        for mask in subsets:
            rows = [w for i,w in enumerate(V) if mask >> i & 1]
            if len(symbols(rows))<n:
                continue
            if n==4:
                rows.extend(rows[::3])
            freq = histogram(rows,n)
            truth = direct_edges(U, rows)
            d = max(1, max(map(len,truth.values())))
            source = Oracle(rows)
            @lru_cache(None)
            def cached(p,a):
                return source.count(p,a)
            def ask(p=(),a=()):
                return cached(frozenset(p),frozenset(a))
            graph = successors(U,ask,d)
            assert graph == truth and source.max_width <= d+1
            for D in vocab:
                # Choose the smallest integer budget admitting this dictionary.
                rho = rng.choice((Fraction(0),Fraction(1,3),Fraction(1,2),
                                  Fraction(2,3),Fraction(1)))
                if rho==0:
                    D = D | symbols(rows)
                fee = sum(len(w) for w in D if len(w)>1)-rho*len(symbols(rows)-D)
                cap = max(2, -(-fee//1))
                cutoff = length_limit(cap,rho)
                longest = [0]
                def query(w):
                    assert 1 <= len(w) <= cutoff
                    longest[0] = max(longest[0],len(w))
                    return freq[w]
                val = evaluate(U,query,D)
                widest = [0]
                def joint(p=(),a=()):
                    widest[0] = max(widest[0],len(set(p)|set(a)))
                    return ask(p,a)
                alt = profile(U,joint,graph,D)
                assert val == alt == savings(rows,D),(rows,D,val,alt)
                assert widest[0]<=width(cap,d)
                joint_reached += int(widest[0]==width(cap,d))
                paired[str(rho)] += 1
                cases += 1
                valid += int(val is not None)
                reached += int(longest[0]==cutoff)
    return dict(seed=7919, cases=cases, feasible=valid, reached_cutoff=reached,
                paired_by_credit=dict(sorted(paired.items())), reached_joint=joint_reached)


def hard_pair(B,rho,swap=False):
    """Force the full width even for optimizing. Prefixes make every row distinct."""
    T = length_limit(B,rho)
    u = tuple(range(T))
    v = tuple(range(T,2*T))
    def split(w):
        return ([w,w[1:-1]],[w[:-1],w[1:]])
    parts = split(u)
    heavy = [u]
    if swap:
        assert T==B
        parts = [a+b for a,b in zip(parts,reversed(split(v)),strict=True)]
        # Two empty rows would coincide only if T=2. There is just one
        # empty row per side, contributed by the winning arm.
        heavy.append(v)
    guarded = [x for w in heavy for x in (w if T==B else w[1:-1])]
    common = []
    marker = -1
    for x in guarded:
        for _ in range(B+1):
            common.extend([(marker,), (marker,x)])
            marker -= 1
    H = max(sum(map(len,w)) for w in parts)+sum(map(len,common))
    M = H+B+1
    for w in heavy:
        for _ in range(M):
            common.extend([(marker,), (marker,)+w])
            marker -= 1
    return heavy, [p+common for p in parts], M


def hard_checks():
    results = []
    for B in range(2,7):
        for rho in (Fraction(0),Fraction(1,7),Fraction(1,2),Fraction(5,6),Fraction(1)):
            T = length_limit(B,rho)
            for swap in ([False,True] if T==B else [False]):
                heavy,pair,M = hard_pair(B,rho,swap)
                assert all(len(rows)==len(set(rows)) for rows in pair)
                assert histogram(pair[0],T-1) == histogram(pair[1],T-1)
                base = symbols(pair[0])
                assert base == symbols(pair[1])
                scores = []
                for w in heavy:
                    D = base | {w}
                    if T>B:
                        D -= {(w[0],),(w[-1],)}
                    assert T-rho*len(base-D)<=B
                    scores.append([savings(rows,D) for rows in pair])
                assert scores[0] == [(M+1)*(T-1),M*(T-1) if T==B else None]
                if swap:
                    assert scores[1] == list(reversed(scores[0]))
                results.append([B,str(rho),T,swap,M,scores])
    return results


def boundary():
    checked = 0
    for B in range(2,15):
        for a,b in ((0,1),(1,7),(49,100),(1,2),(99,100),(1,1)):
            rho = Fraction(a,b)
            T = length_limit(B,rho)
            word = tuple(range(T))
            pos = (word,word[1:-1])
            neg = (word[:-1],word[1:])
            assert histogram(pos,T-1) == histogram(neg,T-1)
            D = {word} | {(i,) for i in word[1:-1]}
            if rho==0:
                D |= symbols(pos)
            assert T-rho*len(symbols(pos)-D) <= B
            a1,a2 = (evaluate(word,histogram(rows,T).__getitem__,D) for rows in (pos,neg))
            assert a1==T-1 and a2==(0 if rho==0 else None)
            checked += 1
    # Without the unique-position premise, even a dictionary of cost two
    # can distinguish rows that agree up to any prescribed finite cutoff.
    for L in range(1,33):
        m=2*(L+1)
        a=((0,)*m,(0,)*(m-2))
        b=((0,)*(m-1),(0,)*(m-1))
        assert histogram(a,L)==histogram(b,L)
        D={(0,), (0,0)}
        assert savings(a,D)==savings(b,D)+1
    return dict(ordered=checked, repetitions=32)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(evaluation=audit(), boundaries=boundary(),
                          decisions=hard_checks()),indent=2))
