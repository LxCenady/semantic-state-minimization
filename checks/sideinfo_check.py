"""Compare compressed pair tests with full context products and actual words."""
from collections import Counter
from itertools import product
from random import Random
import json

from sideinfo import factors
from filtration import filtration
from short import probes,short_basis
from sideinfo import (Machine,compile_plan,context_product,decode,dimensions,
                      encode,hard_family,paths,sub,witness)


def canonical(delta):
    n,b = len(delta),len(delta[0])
    weights = [[tuple(int(k==p*b+a) for k in range(n*b))
                for a in range(b)] for p in range(n)]
    return Machine(delta,weights)


def strong(delta):
    return all(len(paths(delta,p))==len(delta) for p in range(len(delta)))


def probe(M,K,stats,expanded=False):
    h,r,j,B = dimensions(M,K)
    assert j<len(M.states)
    assert h<=r<=M.width
    if expanded:
        assert r==context_product(M,K)
        stats["context_products"] += 1
    small = list(probes(M,K))
    assert len(small)==r
    for d,x,y in small:
        assert factors(x,K)==factors(y,K)
        assert sub(M.run(x)[1],M.run(y)[1])==d
        stats["short_pairs"] += 1
        stats["largest_short_pair"] = max(stats["largest_short_pair"],len(x))
    for vec,tag in B[:h]:
        ws = hard_family(M,K,tag,3)
        a = factors(ws[0],K)
        z = M.run(ws[0])
        for i,w in enumerate(ws[1:],1):
            assert factors(w,K)==a and len(w)==len(ws[0])
            y = M.run(w)
            assert z[0]==y[0] and sub(y[1],z[1])==tuple(i*t for t in vec)
        stats["repeat_families"] += 1
    for vec,tag in B[h:]:
        s,a,b = witness(M,K,tag)
        x,y = s+a,s+b
        assert factors(x,K)==factors(y,K)
        t,z = M.run(x)
        assert t==M.run(y)[0]==M.run(s)[0]
        assert sub(z,M.run(y)[1])==vec
        assert factors(s+a+b+b,K)==factors(s+b+b+a,K)
        stats["signed_pairs"] += 1
    stats["probes"] += 1
    return h,r


def all_graphs():
    rows = []
    stats = Counter()
    for n in range(1,4):
        count = 0
        patterns = Counter()
        for flat in product(range(n),repeat=2*n):
            delta = [flat[2*i:2*i+2] for i in range(n)]
            if not strong(delta):
                continue
            count += 1
            M = canonical(delta)
            profile = []
            for k in range(1,2+n*(n-1)//2):
                h,r = probe(M,k,stats,expanded=k<=3)
                profile.append(r)
            assert sorted(profile,reverse=True)==profile
            d,curve = filtration(M)
            assert d==h and profile==[curve[min(i,len(curve)-1)] for i in range(len(profile))]
            assert dimensions(M,10**15)[:2]==(h,r)
            patterns['/'.join(map(str,[h]+profile))] += 1
        rows.append(dict(states=n,machines=count,direct_then_residual=dict(sorted(patterns.items()))))
    return dict(graphs=rows,totals=dict(sorted(stats.items())))


def random_checks(rng):
    stats = Counter()
    for n in range(2,7):
        found = 0
        while found<12:
            b = 2+found%2
            delta = [[rng.randrange(n) for _ in range(b)] for s in range(n)]
            if not strong(delta):
                continue
            weights = [[[rng.randrange(-4,5) for _ in range(4)]
                        for _ in range(b)] for _ in range(n)]
            found += 1
            M = Machine(delta,weights)
            stats["machines"] += 1
            d,curve = filtration(M)
            for K in (1,2,3,6,11):
                assert probe(M,K,stats,expanded=K<=2)==(d,curve[min(K,len(curve))-1])
                plan = compile_plan(M,K,170)
                for length in (0,1,4,13,43,91,170):
                    w = tuple(rng.randrange(b) for _ in range(length))
                    ans = decode(M,plan,encode(M,plan,w),factors(w,K))
                    assert ans==M.run(w)[1]
                    stats["decodes"] += 1
    return dict(sorted(stats.items()))


def mixed():
    # Track #1, #11, #101, disjoint 11 count and #1 at even one-based indices.
    states = [(0,0,0)]
    nxt,vec = [],[]
    for past,odd,parity in states:
        row = []
        for x in (0,1):
            t = ((past%2)*2+x,1-odd if x else 0,1-parity)
            if t not in states:
                states.append(t)
            row.append(states.index(t))
        nxt.append(row)
        vec.append([[0]*5,[1,past%2,int(past==2),odd,parity]])
    return Machine(nxt,vec)


def direct(w):
    return (sum(w),sum(x*y for x,y in zip(w,w[1:])),
            sum(x*(1-y)*z for x,y,z in zip(w,w[1:],w[2:])),
            sum(len(t)//2 for t in ''.join(map(str,w)).split('0')),sum(w[1::2]))


def examples(rng):
    M = mixed()
    assert strong(M.nxt)
    assert filtration(M)==(1,(4,3,2))
    data = []
    count = 0
    for K in (1,2,3,4,8,11,19):
        h,r,j,B = dimensions(M,K)
        assert h==1 and r==max(2,5-K)
        plan = compile_plan(M,K,200)
        for t in range(12):
            w = tuple(rng.randrange(2) for _ in range(rng.randrange(201)))
            assert decode(M,plan,encode(M,plan,w),factors(w,K))==direct(w)
            count += 1
        data.append([K,h,r,j,[v[4] for v in plan[3]]])
    assert dimensions(M,10**50)[:3]==(1,2,2)
    assert len(short_basis(M,10**50))==2
    # Find actual short equal-histogram inputs separating each nonlocal output.
    k = 4
    pairs = []
    cells = {}
    for n in range(1,16):
        for w in product(range(2),repeat=n):
            key = frozenset(factors(w,k).items())
            v = direct(w)
            prev = cells.setdefault(key,[])
            for x,u in prev:
                d = sub(v,u)
                if d[3] and not d[4] and not any(a[-1][3] for a in pairs):
                    pairs.append([x,w,d])
                if d[4] and not d[3] and not any(a[-1][4] for a in pairs):
                    pairs.append([x,w,d])
            prev.append((w,v))
            if len(pairs)==2:
                return dict(states=len(M.states),columns=["K","h","r_K","context_depth","moduli_at_200"],
                            outputs=data,decodes=count,at_ten_to_fifty=[1,2,2],
                            equal_K4_pairs=pairs)
    raise AssertionError("missing separating words")


if __name__=="__main__":
    assert __debug__
    rng = Random(81638)
    print(json.dumps(dict(seed=81638,all_binary=all_graphs(),random=random_checks(rng),
                          mixed=examples(rng)),indent=2))
