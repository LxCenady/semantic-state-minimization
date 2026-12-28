"""Independent bounded path tests and stream checks for normalized memories."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random
import json

from observable import affine,row,obs,step,Tests
from probes import corridor,rotation,compressed


def brute(T,p,x,y,H):
    active = [(p,x,y)]
    for t in range(H+1):
        nxt = []
        for q,a,b in active:
            for u,v in T.reads[q]:
                if obs(row(u),row(v),a)!=obs(row(u),row(v),b):
                    return t
            if t==H:
                continue
            for j in T.out[q]:
                _,z,A = T.edges[j]
                nxt.append((z,step(A,a),step(A,b)))
        active = nxt
    return None


def audit(rng,stats):
    for rep in range(48):
        d,P = 2,1+rep%2
        edges,reads = [],[]
        for p in range(P):
            for i in range(2):
                A,b = [],[]
                for _ in range(d):
                    r = rng.randrange(d)
                    g = rng.choice((Q(0),Q(1,3),Q(1,2),Q(1)))
                    A.append([g*int(j==r) for j in range(d)])
                    b.append((1-g)*rng.randrange(2))
                edges.append((p,(p+i)%P,affine(A,b)))
            u = [rng.randrange(3) for _ in range(d+1)]
            v = [rng.randrange(2) for _ in range(d)]+[1]
            reads.append([] if p and rep%3==0 else [(u,v)])
        T = Tests(d,reads,edges)
        stats["machines"] += 1
        for p,paths in enumerate(T.paths):
            for w,j,u,v in paths:
                for x in product(range(2),repeat=d):
                    assert obs(u,v,x)==T.execute(p,w,j,x)
                    stats["pullback_values"] += 1
            for _ in range(6):
                x = row(Q(rng.randrange(3),2) for i in range(d))
                y = T.corner(p,x)
                stats["rank_"+str(T.rank(p,x))] += 1
                assert brute(T,p,x,y,P*comb(d+1,2)) is None
                z = row(Q(rng.randrange(3),2) for i in range(d))
                w = T.witness(p,x,z)
                t = brute(T,p,x,z,P*comb(d+1,2))
                assert (None if w is None else len(w[0]))==t
                if w is not None:
                    assert T.execute(p,*w,x)!=T.execute(p,*w,z)
                stats["brute_pairs"] += 2


def delays():
    table = []
    for p in range(1,15):
        T,x,y = corridor(p)
        w,j = T.witness(0,x,y)
        assert len(w)==2*p-1 and T.size==2*p
        assert T.execute(0,w,j,x)!=T.execute(0,w,j,y)
    for m,n in [(2,3),(3,4),(4,5),(5,7),(7,8),(8,9)]:
        g = 1-Q(1,2*m*n)
        T,x,y = rotation(m,n)
        w,j = T.witness(0,x,y)
        assert len(w)==m*n-1
        assert T.size==m*(n+1) and T.rank(0,x)==m+n
        assert T.rank(0,(0,)*m+(1,)*n)==m
        for t in range(m*n):
            a,c = [T.execute(0,w[:t],j,z) for z in (x,y)]
            assert (a!=c)==(t==m*n-1)
        v = g**(m*n-1)
        assert abs(a-c)==v*v/(16*(4+v))>Q(1,320)
        # Any common choice of gates still has the same first possible time.
        U,z,h = rotation(m,n,[Q(1,2),g])
        assert len(U.witness(0,z,h)[0])==len(w)
        table.append(dict(m=m,n=n,dimension=m+n,tests=T.size,first=len(w),
                          gap_millionths=int(abs(a-c)*10**6)))
    return dict(corridors=14,rotations=table)


def streaming(rng):
    T = compressed()
    rank = T.generic_rank(0)
    assert T.size==3 and rank==2
    N = 32
    x = row([Q(1,3),Q(5,9),Q(3,7),Q(2,7)])
    c = T.quantize(0,x,N)
    worst = 0
    states = set()
    for _ in range(900):
        pred = T.signature(0,c)[0]
        true = T.signature(0,x)[0]
        err = abs(pred-true)
        assert err<=Q(3,N)
        worst = max(worst,err)
        states.add(c)
        H = rng.choice(T.edges)[2]
        x = step(H,x)
        c = T.quantize(0,step(H,c),N)
    return dict(raw=4,rank=rank,basis=T.size,rounds=900,distinct_states=len(states),
                worst_millionths=int(worst*10**6),bound=str(Q(3,N)))


if __name__=="__main__":
    assert __debug__
    rng = Random(211995)
    stats = Counter()
    audit(rng,stats)
    print(json.dumps(dict(seed=211995,audit=dict(stats),probes=delays(),
                          stream=streaming(rng)),indent=2))
