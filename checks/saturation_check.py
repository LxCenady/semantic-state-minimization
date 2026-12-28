"""Score reconstruction with no access to the input at decoding time."""
from functools import lru_cache
from itertools import product
from random import Random
import json

from locality import gain,menus
from saturation import reconstruct,loops


def check(m,budget,L,spelling,rng,exhaustive=False):
    k = budget//2 if spelling else budget
    assert L>=3
    alphabet = range(m)
    rows = [(0,1,2,0,1,2),(0,)*11,(2,)*21]
    rows += [tuple(rng.randrange(m) for _ in range(rng.randrange(7,32))) for j in range(5)]
    def score(D):
        return sum(gain(w,D) for w in rows)
    base = score(loops(range(k)))

    @lru_cache(None)
    def oracle(D):
        assert len(set(D))==len(D)
        assert all(2<=len(w)<=L and all(x in alphabet for x in w) for w in D)
        if spelling:
            assert 0<=budget-sum(map(len,D))<=1
        else:
            assert len(D)==budget
        return score(D)-base

    read = reconstruct(m,budget,L,oracle,spelling)
    if exhaustive:
        ds = menus(alphabet,k,L,spelling=budget if spelling else None)
    else:
        ds = [(),((0,1),(1,2))]
        for _ in range(220):
            D = set()
            left = budget
            for i in range(rng.randrange(1,k+1)):
                if spelling and left<2:
                    break
                w = rng.choice(rows)
                length = rng.randrange(2,min(len(w),left if spelling else L)+1)
                j = rng.randrange(1+len(w)-length)
                D.add(w[j:j+length])
                left -= length
            ds.append(tuple(sorted(D)))
    for D in ds:
        assert read(D)==score(D)
    return dict(alphabet=m,mode="spelling" if spelling else "count",budget=budget,
                length=L,exhaustive=exhaustive,decodes=len(ds),
                distinct_maximal_queries=oracle.cache_info().currsize)


if __name__=="__main__":
    assert __debug__
    cases = 0
    for n in range(9):
        for w in product(range(3),repeat=n):
            a,b,t = (0,1),(1,2),(0,1,2)
            assert 2*gain(w,(a,b))==2*gain(w,(a,))+2*gain(w,(b,))-gain(w,(t,))
            cases += 1
    r = Random(24251)
    tests = [check(4,2,3,False,r,True),check(4,4,4,True,r,True)]
    for k,L in [(2,5),(3,3),(4,4),(7,5)]:
        tests.append(check((k-1)*(L-1)+2,k,L,False,r))
    for B in (5,6,9,19):
        tests.append(check(B,B,B,True,r))
    print(json.dumps(dict(seed=24251,identity=cases,tests=tests),indent=2))
