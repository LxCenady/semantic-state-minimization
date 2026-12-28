"""Independent alternating-product enumeration and strict-power witnesses."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from random import Random
import json

from products import product_table, q, rank, completion
from powers import (analyze, check_certificate, construct_cycle, power_entry,
                    simple_cycle)


def cycles(m,n):
    """List each simple bipartite cycle once, independently of graph traversal."""
    for k in range(2,min(m,n)+1):
        for R in combinations(range(m),k):
            for tail in permutations(R[1:]):
                I = (R[0],)+tail
                for J in permutations(range(n),k):
                    if J[0]<J[-1]:
                        yield tuple(i*n+j for i,j in zip(I,J)),tuple(
                            i*n+j for i,j in zip(I[1:]+I[:1],J))


def brute(flat,m,n,tests):
    # Independent test of the two classical properties.
    if not any(flat):
        return "zero"
    for edges,other in tests:
        if all(flat[i] is not None for i in edges+other):
            if prod(flat[i] for i in edges)!=prod(flat[i] for i in other):
                return "exponential"
    for i,j in product(range(m),range(n)):
        if flat[n*i+j]==0 and any(flat[n*i:n*i+n]) and any(flat[j::n]):
            return "linear"
    return "constant"


def audit_classification():
    exhaustive,seeded = Counter(),Counter()
    m=n=3
    tests = list(cycles(m,n))
    assert len(tests)==15
    witnesses = {}
    for t in product((None,0,1),repeat=m*n):
        M = [list(t[i:i+n]) for i in range(0,len(t),n)]
        c = analyze(M)
        assert c["case"]==brute(t,m,n,tests)
        check_certificate(M,c)
        exhaustive[c["case"]] += 1
        witnesses.setdefault(c["case"],M)
    rng = Random(4523)
    tests = list(cycles(4,4))
    for _ in range(450):
        t = tuple(rng.choice((None,None,0,-1,1,Q(2,3),3)) for _ in range(16))
        M = [list(t[i:i+4]) for i in range(0,16,4)]
        c = analyze(M)
        assert c["case"]==brute(t,4,4,tests)
        check_certificate(M,c)
        seeded[c["case"]] += 1
    return dict(ternary_3_3=dict(sorted(exhaustive.items())),seed=4523,
                rational_4_4=dict(sorted(seeded.items())))


def audit_positive():
    rng = Random(167)
    tested = known = linear = 0
    for _ in range(96):
        m,n=3,4
        a = [rng.choice((-1,0,1,2)) for _ in range(m)]
        b = [rng.choice((1,Q(1,3),-1)) for _ in range(n)]
        p = [rng.randrange(3) for _ in range(m)]
        r = [rng.randrange(3) for _ in range(n)]
        M = [[None if p[i]<r[j] or not rng.randrange(4)
              else a[i]*b[j]*int(p[i]==r[j]) for j in range(n)] for i in range(m)]
        c = analyze(M)
        assert c["case"]!="exponential"
        check_certificate(M,c)
        for N in (1,2,3):
            for I in product(range(m),repeat=N):
                for J in product(*([j for j,x in enumerate(M[i]) if x is not None] for i in I)):
                    assert power_entry(c,I,J)==prod(M[i][j] for i,j in zip(I,J))
                    known += 1
            if c["case"]=="linear":
                top,bottom,first,last = c["triangle"]
                path_rows = [(bottom,)*j+(top,)*(N-j) for j in range(N+1)]
                path_cols = [(last,)*j+(first,)*(N-j) for j in range(N+1)]
                for i,I in enumerate(path_rows):
                    for j,J in enumerate(path_cols[:i+1]):
                        z = prod(M[a][b] for a,b in zip(I,J))
                        assert bool(z)==(i==j)
                linear += 1
            tested += 1
    return dict(seed=167,powers=tested,prescriptions=known,triangles=linear)


def audit_cycles():
    examples = []
    for m in range(2,11):
        for last in (Q(3,2),0,-1,1):
            M = simple_cycle(m,last)
            c = analyze(M)
            check_certificate(M,c)
            if last==1:
                assert c["case"]=="constant"
            else:
                assert c["lower"]==Q(m,m-1)
                assert q(M)==(2 if m==2 else 1)
    for m,p in ((3,1),(3,2),(3,3),(3,4),(3,5),(4,3),(5,3)):
        M = simple_cycle(m)
        ids,U,V = construct_cycle(M,p)
        k = len(V[0])
        checked = 0
        for (h,x),I in zip(U,ids):
            for v,J in enumerate(ids):
                vals = [M[i][j] for i,j in zip(I,J)]
                if None not in vals:
                    assert x*V[v][h]==prod(vals)
                    checked += 1
        assert checked==(2*m)**p and Q(m,m-1)**p<=k
        # A direct product of the singular cycle masks has the predicted
        # two ranks. Verify both by elimination for small squares.
        if p<=3 and m==3:
            X = [[int(i==j)-int(i==(j+1)%m) for j in range(m)] for i in range(m)]
            Z = X
            T = M
            for _ in range(p-1):
                Z = product_table(Z,X,False)
                T = product_table(T,M,False)
            Y = [[a*(0 if b is None else b) for a,b in zip(u,w)] for u,w in zip(Z,T)]
            assert rank(Z)==(m-1)**p and rank(Y)==m**p
        examples.append(dict(rows=m,power=p,mask_rank=(m-1)**p,
                             weighted_rank=m**p,cover=k,verified=checked))
    return dict(single_cycle_tests=36,powers=examples)


def pentagon():
    # Conflict graph in natural cycle order. This is the same as the
    # pentagon in products.py after the permutation i -> 2i mod 5.
    M = [[1 if i==j else (0 if (i-j)%5 in (1,4) else None)
          for j in range(5)] for i in range(5)]
    # Each vector is its exponent of z followed by two constant coordinates.
    L = [(0,1,0),(0,0,1),(1,1,1),(2,0,1),(1,1,1)]
    R = [(0,1,0),(0,0,1),(-1,1,0),(-2,-1,1),(-1,0,1)]
    examples = []
    for n in (1,2,3):
        seen = 0
        for I in product(range(5),repeat=n):
            for J in product(*([(i-1)%5,i,(i+1)%5] for i in I)):
                y = 1
                deg = 0
                for i,j in zip(I,J):
                    a,x1,x2 = L[i]
                    b,y1,y2 = R[j]
                    y *= x1*y1+x2*y2
                    deg += a+b
                assert y==0 or deg>=0
                assert (y if deg==0 else 0)==int(I==J)
                seen += 1
        examples.append(dict(power=n,prescribed=seen))
    assert q(M)==2
    return examples


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(classification=audit_classification(),low=audit_positive(),
                          cycles=audit_cycles(),pentagon=pentagon()),indent=2))
