"""Continuous transition interval certificates and exhaustive discrete minimax."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import ceil
from random import Random
import json

from leak import (required,error,lattice,nearest,grid_step,is_invariant,
                  digital_bound,minimax)


def invariant_checks(stats):
    # Enumerate all rational candidate intervals up to a chosen mesh, allowing
    # arbitrary overlaps, unequal widths and redundant states.
    for m in [4,5,6]:
        for eta in [Q(1,3),Q(1,2),Q(2,3),Q(1)]:
            for j in range(1,(m+1)//2):
                e = Q(j,m)
                cells = [(Q(x,m),Q(y,m)) for x in range(m+1)
                         for y in range(x,min(m,x+2*j)+1)]
                for k in range(1,min(4,required(eta,e))+1):
                    for items in combinations(cells,k):
                        if items[0][0] or not any(h==1 for _,h in items):
                            continue
                        stats["interval_families"] += 1
                        if is_invariant(items,eta,e):
                            stats["invariant"] += 1
                            assert k>=required(eta,e)
                            for i in range(1,4*m):
                                x = Q(i,4*m)
                                if not e<x<1-e:
                                    continue
                                r,c = max((((h-l)/2,(l+h)/2) for l,h in items),
                                          key=lambda a:a[0]-abs(a[1]-x))
                                assert abs(c-x)<=eta*r
                                stats["potential"] += 1


def stream_checks(stats):
    rng = Random(18023)
    for n in [1,2,3,4,5,8,13,25,53]:
        for eta in [Q(1,7),Q(1,3),Q(1,2),Q(15,16),Q(1)]:
            eps = error(eta,n)
            grid = lattice(eta,eps)
            assert len(grid)==n and required(eta,eps-Q(1,10**6))>n
            assert is_invariant([(c-eps,c+eps) for c in grid],eta,eps)
            stats["continuous_certificates"] += 1
            i = nearest(0,grid)
            x = Q(0)
            for t in range(150):
                a = rng.choice([Q(0),Q(1),Q(rng.randrange(2501),2500)])
                gate = rng.choice([eta,1-(1-eta)/2,Q(1)])
                x = (1-gate)*x+gate*a
                i = grid_step(i,a,gate,grid)
                assert abs(grid[i]-x)<=eps
                stats["stream_steps"] += 1


def discrete(stats):
    result = []
    for n,b in [(1,2),(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)]:
        for eta in [Q(1,2),Q(1,3),Q(3,4)]:
            e,table,count = minimax(eta,n,b)
            assert digital_bound(eta,e,Q(1,b-1))<=n
            assert e<=error(eta,n)
            if b==2 and eta==Q(1,2):
                assert e==Q(1,2*n)
            if b==2 and eta==Q(3,4) and n in [1,2,4]:
                assert e==Q(1,2*n*n)
            stats["reachable_machines"] += count
            result.append(dict(eta=str(eta),states=n,alphabet=b,best_error=str(e),
                               continuum_error=str(error(eta,n)),table=table,count=count))
    return result


if __name__=="__main__":
    assert __debug__
    stats = Counter()
    invariant_checks(stats)
    stream_checks(stats)
    tests = discrete(stats)
    eta,eps = Q(1,100),Q(1,1000)
    n = required(eta,eps)
    assert n==49_901 and error(eta,n)==eps<error(eta,n-1)
    example = dict(eta=str(eta),eps=str(eps),snapshot=ceil(1/(2*eps)),
                   online=n,bits=(n-1).bit_length(),digital_lower_bounds={
                       str(i): digital_bound(eta,eps,Q(1,2**i-1)) for i in [8,10,12,16,24]})
    print(json.dumps(dict(seed=18023,example=example,stats=dict(stats),tests=tests),indent=2))
