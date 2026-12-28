"""Exhaustive small obstructions and explicit covers for the diagonal regime."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb
from random import Random
import json

from diagonal import (binary_core,binary_height,columns,construction,limit,missing,
    obstruction,ordinary_extensions,partial_valid,representatives,trace_counts,weight)


def check_width(p,stop,first_triple):
    """Enumerate columns trimmed to excess 2 or 3, up to new row labels.

    All choices of one block per selected column must have union size <=
    p-1 plus the number of selected columns. Keep this condition through
    p selections. The first column is normalized. Repetitions are allowed.
    """
    assert p in (2,3)
    if first_triple:
        assert p==3
        start = (7,24)  # {0,1,2} and {3,4}
    else:
        start = tuple(3<<(2*i) for i in range(p))
    initial = sum(x.bit_count() for x in start)
    seen = Counter()
    peak = 0

    def go(depth,n,prior,pairs):
        nonlocal peak
        peak = max(peak,n)
        seen[depth] += 1
        assert depth<stop
        def allowed(a):
            return (all((a|b).bit_count()<=p+1 for b in prior) and
                    all((a|b).bit_count()<=p+2 for b in pairs))
        def extend(blocks,left,m):
            if not left:
                extra = frozenset(a|b for a in blocks for b in prior) if p==3 else frozenset()
                go(depth+1,m,prior|frozenset(blocks),pairs|extra)
                return
            k = left[0]
            old = [j for j in range(n) if not any(b>>j&1 for b in blocks)]
            for count in range(k+1):
                fresh = ((1<<count)-1)<<m
                for s in combinations(old,k-count):
                    a = sum(1<<i for i in s)|fresh
                    if blocks and blocks[-1].bit_count()==k and blocks[-1]>=a:
                        continue
                    if allowed(a):
                        extend(blocks+(a,),left[1:],m+count)
        if first_triple:
            extend((),(3,2),n)
        extend((),(2,)*p,n)
    go(1,initial,frozenset(start),frozenset())
    return dict(excess=p,first_triple=first_triple,stop=stop,largest_support=peak,
                surviving=[seen[i] for i in range(1,stop+1)])


def eight():
    # 8 rows, 5 columns. Labels of the singletons are immaterial.
    parts = [[(0,1,2),(3,4)]]+2*[[(0,3),(1,4),(2,5)]]+2*[[(0,4),(1,5),(2,3)]]
    rows = []
    for blocks in parts:
        letters = [None]*8
        for i,b in enumerate(blocks):
            for v in b:
                letters[v] = i
        nextletter = len(blocks)
        for j in range(8):
            if letters[j] is None:
                letters[j] = nextletter
                nextletter += 1
        assert nextletter==5
        rows.append(letters)
    return list(zip(*rows))


def direct(rows):
    n = len(rows[0])
    hits = Counter()
    for target in product(range(n),repeat=n):
        k = sum(all(x!=y for x,y in zip(row,target)) for row in rows)
        assert k>0
        hits[k] += 1
    assert sum(hits.values())==n**n
    return {str(i):hits[i] for i in sorted(hits)}


def covers():
    literal = {}
    for n in range(2,7):
        rows = eight() if n==5 else construction(n)
        assert len(rows)==[0,0,4,5,7,8,10][n]
        literal[str(n)] = direct(rows)
        assert missing(rows) is None
    pairs = 0
    for n in list(range(2,33))+[99,301,512]:
        h,sets = binary_core(n)
        assert len(sets)==n
        for u,v in combinations(sets,2):
            assert u&v and u-v and v-u and len(u|v)<h
            pairs += 1
    table = []
    for n in (4,5,6,10,100,10000,10**6,10**12,10**30):
        p = 1
        while limit(p)<n:
            p += 1
        lo = max(p,3 if n<6 else 4)
        hi = 3 if n==5 else binary_height(n)-2
        assert lo<=hi
        table.append([n,lo,hi])
    return dict(eight_rows=eight(),literal_histograms=literal,array_pairs=pairs,
                diagonal_2_to_10=[4,5,7,8,10,11,12,13,14],
                bounds_columns=["n","lower_excess","upper_excess"],bounds=table)


def traces():
    tested = explicit = total = 0
    def rec(hs,cost):
        nonlocal tested,explicit,total
        counts = trace_counts(hs)
        assert sum(weight(i)*a for i,a in enumerate(counts))<=3*2**cost
        tested += 1
        if cost<=7:
            counts2 = [0]*len(counts)
            for s in range(1<<sum(hs)):
                pos = 0
                total += 1
                for h in hs:
                    if (s>>pos).bit_count()>h:
                        break
                    pos += h
                else:
                    counts2[s.bit_count()] += 1
            assert counts==counts2
            explicit += 1
        for more in range(1,13-cost):
            rec(hs+[more+1],cost+more)
    rec([],0)
    for h in range(2,70):
        for t in range(1,h+1):
            assert all(Q(comb(h,j)*t,t+j)<=comb(h-1,j) for j in range(h-t+1))
        assert 3+sum(Q(comb(h,j),j) for j in range(1,h+1))<=3*2**(h-1)
    return dict(sequences=tested,literal_sequences=explicit,literal_subsets=total)


def all_small():
    out = []
    for n,p in [(2,1),(2,2),(3,1),(3,2)]:
        points = list(product(range(n),repeat=n))
        masks = {v:sum(1<<i for i,w in enumerate(points) if all(x!=y for x,y in zip(v,w)))
                 for v in points}
        full = (1<<len(points))-1
        valid = answered = tested = 0
        for rows in combinations(points,n+p):
            u = 0
            for v in rows:
                u |= masks[v]
            tested += 1
            valid += (u==full)
            b = missing(rows)
            if b is not None:
                answered += 1
                assert not (u>>points.index(b))&1
        assert tested==comb(n**n,n+p)
        out.append(dict(n=n,p=p,instances=tested,covers=valid,blockers_returned=answered))
    return out


def exchange_family(n,p,tips):
    base = [frozenset(range(p)),frozenset((p,p+1))]
    cols = [tuple(base)]
    for j in range(1,n):
        cols.append(tuple(frozenset((i,p+(i+j)%tips)) for i in range(p)))
    return tuple(cols)


def blockers():
    stats = Counter()
    rng = Random(3186)
    for p,n in product(range(1,12),range(2,17)):
        for _ in range(11):
            rows = [tuple(rng.randrange(n) for _ in range(n)) for _ in range(n+p)]
            parts = columns(rows)
            mode,chosen = obstruction(parts,p)
            stats[mode] += 1
            if mode=="bound":
                continue
            ids = representatives(parts,p,chosen)
            word = [rows[v][i] for i,v in enumerate(ids)]
            assert all(any(x==y for x,y in zip(r,word)) for r in rows)
    probes = []
    for p in range(2,6):
        n = limit(p)+1
        for tips in (p,3*p):
            parts = exchange_family(n,p,tips)
            mode,path = obstruction(parts,p)
            assert mode=="exchange" and partial_valid(parts,p,path)
            probes.append([p,n,tips,len(path)])
    p,n = 4,32
    parts = exchange_family(n,p,9)
    mode,chosen = obstruction(parts,p)
    assert mode=="exchange"
    variants = list(ordinary_extensions(parts,p,chosen))
    assert len(variants)==len(set(variants))>n+p
    for word in variants:
        reached = set()
        for i,x in enumerate(word):
            sec = next((b for b in parts[i] if x in b),{x})
            assert x==min(sec)
            reached.update(sec)
        assert len(reached)==n+p
    return dict(seed=3186,random_modes=dict(sorted(stats.items())),
                exchange_columns=["excess","n","tips","selected"],
                exchange_probes=probes,distinct_ordinary_blockers=len(variants))


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(traces=traces(),bounded_search=[check_width(2,4,False),
                         check_width(3,6,True),check_width(3,6,False)],
                         covers=covers(),small=all_small(),blockers=blockers()),indent=2))
