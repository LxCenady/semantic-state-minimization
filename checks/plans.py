"""Exact prefix-affine compression vs complete enumeration on small DAGs."""
from fractions import Fraction
from random import Random
from itertools import product
import json

def vec(s,m):
    return tuple(int(bool(s & (1<<i))) for i in range(m))

def minus(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))

def basis(sets,m):
    base=vec(sets[0],m)
    piv={}
    reps=[sets[0]]
    for s in sets[1:]:
        row=minus(vec(s,m),base)
        for i,p in piv.items():
            if row[i]:
                row=minus(row,[row[i]*x for x in p])
        if any(row):
            i=next(j for j,x in enumerate(row) if x)
            piv[i]=tuple(Fraction(x,row[i]) for x in row)
            reps.append(s)
    return reps,base,tuple(piv.values())

def solve(layers,c):
    m=len(c)
    def charge(s):
        return sum(x for i,x in enumerate(c) if s>>i&1)
    def credit(p,s):
        return sum(x*c[i] for i,x in enumerate(p) if s>>i&1)
    profiles=[]
    reps=[0]
    for layer in layers:
        reps,base,rows=basis(reps,m)
        profiles.append((base,rows))
        reps=[p|s for p in reps for s,_ in layer]
    suffix=[(0,0)]
    largest=1
    for layer,(base,rows) in reversed(list(zip(layers,profiles,strict=True))):
        keep={}
        for (s,cost),(r,d) in product(suffix,layer):
            u=s|r
            y=cost+d+charge(r&~s)
            key=tuple(credit(p,u) for p in rows)
            val=(y-credit(base,u),u,y)
            if key not in keep or val<keep[key]:
                keep[key]=val
        suffix=[(s,cost) for _,s,cost in keep.values()]
        largest=max(largest,len(suffix))
    assert len(suffix)==1
    return suffix[0][1],largest

def brute(layers,c):
    def total(path):
        used=0
        cost=0
        for r,d in path:
            used |= r
            cost += d
        return cost+sum(x for i,x in enumerate(c) if used>>i&1)
    return min(map(total,product(*layers)))

if __name__=='__main__':
    assert __debug__
    rng=Random(1907)
    peak=0
    for _ in range(1000):
        m=rng.randrange(1,9)
        c=[rng.randrange(11) for _ in range(m)]
        layers=[[(rng.randrange(1<<m),rng.randrange(8)) for _ in range(rng.randrange(1,5))]
                for _ in range(rng.randrange(1,8))]
        val,size=solve(layers,c)
        assert val==brute(layers,c)
        peak=max(peak,size)
    print(json.dumps(dict(instances=1000,peak_keys=peak,seed=1907)))
