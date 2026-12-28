"""Identify optimal-segmentation score gaps using membership in the winner set.

Support independent continuations or a single append-only sequence.
An extension is a list of (row, multiplicity) pairs. Multiplicities are
nonnegative counts of ordinary inputs.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

from locality import curvature,gain
from ranks import echelon


def parent(D,ref):
    t = min(set(D)-set(ref))
    p = min(set(ref)-set(D))
    assert len(p)==2
    C = tuple(v for v in D if v!=t)
    return tuple(sorted(C+(p,))),C,t,p


def extension(C,t,p,N,level):
    assert -N<=level<=N and len(p)==2 and p!=t and p not in C and t not in C
    b = len(t)-1-gain(t,C+(p,))
    assert b>=1
    count = N+1
    np = count*b+level
    force = N+count*(len(t)-1)+np+1
    return tuple((v,force) for v in C)+((t,count),(p,np))


class AppendOnly:
    """Compile gap thresholds into consecutive nonnegative appends."""
    def __init__(self,ask):
        self.append = ask
        self.extra = Counter()
        self.length = 0
        self.phases = 0

    def phase(self,D,E,C,t,p,N):
        self.phases += 1
        shift = sum(n*(gain(w,D)-gain(w,E)) for w,n in self.extra.items())
        base = N+self.length
        b = len(t)-1-gain(t,E)
        assert b>=1 and abs(shift)<=self.length
        nt,np,force = 0,0,0
        def test(level):
            nonlocal nt,np,force
            assert -N<=level<=N
            z = level+shift
            u = max(base+1,nt,(np-z+b-1)//b)
            v = b*u+z
            f = base+u*(len(t)-1)+v+1
            delta = tuple((w,f-force) for w in C)+((t,u-nt),(p,v-np))
            nt,np,force = u,v,f
            for w,n in delta:
                assert n>=0
                self.extra[w] += n
                self.length += n*(len(w)+1)
            return self.append(D,delta)
        return test


def identify(D,ref,N,ask,lo=None,hi=None):
    """Determine G(D)-G(parent(D)) on a known integer interval."""
    E,C,t,p = parent(D,ref)
    if lo is None:
        lo = -N
    if hi is None:
        hi = N
    assert -N<=lo<=hi<=N
    if lo==hi:
        return lo
    test = (ask.phase(D,E,C,t,p,N) if isinstance(ask,AppendOnly)
            else lambda z: ask(D,extension(C,t,p,N,z)))
    while lo<hi:
        z = (lo+hi+1)//2
        if test(z):
            lo = z
        else:
            hi = z-1
    return lo


def maximal_oracle(ref,N,ask):
    """A simple per-edge solver. No table or basis is needed."""
    @lru_cache(None)
    def read(D):
        if D==ref:
            return 0
        E = parent(D,ref)[0]
        return read(E)+identify(D,ref,N,ask)
    return read


def pivots(rows):
    """Select independent constraints in their input order."""
    d = {}
    for i,row in enumerate(rows):
        v = list(map(Q,row))
        for j,t in d.items():
            if v[j]:
                v = [x-v[j]*y for x,y in zip(v,t,strict=True)]
        j = next((j for j,a in enumerate(v) if a),None)
        if j is not None:
            d[j] = [x/v[j] for x in v]
            yield i


def from_bits(ds,basis,N,K,hist,ask):
    """Recover the vector of maximal scores relative to ds[0].

    basis spans the tail of those same differences. ds lists all k-sets
    and ds[0] is made entirely of bigrams.
    """
    d = len(basis)
    ref = ds[0]
    assert all(len(t)==2 for t in ref)
    ids = {D:i for i,D in enumerate(ds)}
    edge = [(i,ids[parent(D,ref)[0]]) for i,D in enumerate(ds) if i]
    rows = [[v[i]-v[j] for v in basis] for i,j in edge]
    chosen = list(pivots(rows))
    assert len(chosen)==d
    L = max(len(t) for D in ds for t in D)
    short,weighted = [],[]
    for D in ds:
        data = [(n*curvature(w,D),len(w)) for w,n in hist.items()]
        short.append(sum(v for v,t in data))
        weighted.append(sum(v*(K+1-t) for v,t in data))
    equations = []
    for u in chosen:
        i,j = edge[u]
        lo,hi = -N,N
        if K:
            numer = weighted[i]-weighted[j]
            err = (L-1)*N
            lo = max(-N,-((err-numer)//K))
            hi = min(N,(numer+err)//K)
        gap = identify(ds[i],ref,N,ask,lo,hi)
        equations.append(rows[u]+[gap-short[i]+short[j]])
    mat,idx = echelon(equations,d)
    assert len(idx)==d
    recovered = []
    for i,t in enumerate(short):
        gap = t-short[0]+sum(row[-1]*v[i] for row,v in zip(mat,basis,strict=True))
        assert int(gap)==gap
        recovered.append(int(gap))
    return tuple(recovered)
