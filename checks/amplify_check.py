"""Exact checks for fractional completions, supported masks and order bounds."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb,prod
from random import Random
import json

from amplify import (block_scale, certify_blocks, check_power, cycle_lift, cycle_power, irrational_table,
                     powers, quadratic_lift, ratio, rays, width_step)
from products import product_table,q,rank
from powers import simple_cycle
from ranks import dot


def block_powers(M,A,B,ns):
    d,r = certify_blocks(M,A,B)
    samples = []
    width = 1
    for n in range(1,max(ns)+1):
        width = width_step(width,r,d)
        if n in ns:
            U,V = powers(A,B,n)
            assert len(U[0])==len(V[0])==width
            entries = check_power(M,n,U,V)
            samples.append(dict(n=n,width=width,entries=entries))
    return samples


def cycles():
    count = 0
    for k in range(2,11):
        for c in (-1,2,Q(5,7),Q(-2,3)):
            M = simple_cycle(k,c)
            for d in range(1,k):
                A,B = cycle_lift(k,c,d)
                assert certify_blocks(M,A,B)==(d,d+1)
                count += 1
            mask = [[int(i==j)-int(i==(j+1)%k) for j in range(k)] for i in range(k)]
            assert ratio(M,mask)==Q(k,k-1)
    tests = []
    for k,n in [(3,i) for i in range(1,6)]+[(4,3),(5,3)]:
        U,V = cycle_power(k,2,n)
        tests.append(dict(k=k,n=n,width=len(U[0]),entries=check_power(simple_cycle(k),n,U,V)))
    # The last edge degenerates to a prescribed zero. Interpolate the
    # prescribed products, leaving all unspecified terms unconstrained.
    zero = simple_cycle(3,0)
    degenerate = []
    for n in range(1,5):
        U,V = [[] for _ in range(3**n)],[[] for _ in range(3**n)]
        for t in range(1,n+2):
            u,v = cycle_power(3,t,n)
            a = (-1)**(t-1)*comb(n+1,t)
            for i in range(len(u)):
                U[i].extend(a*c for c in u[i])
                V[i].extend(v[i])
        checks = check_power(zero,n,U,V)
        degenerate.append(dict(n=n,width=len(U[0]),entries=checks))
    return dict(lifts=count,nonzero=tests,zero=degenerate)


def quadratic():
    M = irrational_table()
    assert q(M)==3 and q(product_table(M,M,False))==9
    for d in range(1,14):
        A,B = quadratic_lift(d)
        assert certify_blocks(M,A,B)==(d,3*d+d%2)
        X = [[dot(u,v) for block in B for v in block] for group in A for u in group]
        assert rank(X)==3*d+d%2
    A,B = quadratic_lift(2)
    a,b = quadratic_lift(1)
    init = ([v[0] for v in a],[v[0] for v in b])
    tests = []
    for n in range(1,4):
        U,V = powers(A,B,n-1,init)
        assert len(U[0])==4*3**(n-1)
        tests.append(dict(n=n,adaptive=3**n,lower=3**n+1,upper=len(U[0]),
                          entries=check_power(M,n,U,V)))
    return dict(block_sizes=13,powers=tests)


def parity():
    M,A,gram,cover = rays()
    assert rank(gram)==4 and ratio(M,gram)==Q(9,2)
    witness = next(t for t in combinations(range(18),4)
                   if all(M[i][j]==0 for i,j in combinations(t,2)))
    assert q(M)==4
    assert all(len(t)==4 and all(M[i][j] is None for i,j in combinations(t,2))
               for t in cover)
    assert certify_blocks(M,A,A)==(2,9)
    return dict(bases=cover,rectangle=witness,vertices=18,mask_rank=4,
                scaled_rank=18,rate="9/2",powers=block_powers(M,A,A,[1,2]))


def masks():
    rng = Random(8013)
    tests = 0
    for _ in range(66):
        M,N = [[[rng.choice([1,-1,0,None]) for _ in range(3)] for _ in range(3)]
               for _ in range(2)]
        M[0][0] = N[0][0] = 1
        d,e = rng.randrange(1,4),rng.randrange(1,3)
        def random_test(P,k):
            out = [[rng.randrange(-2,3) if P[i//k][j//k] is not None else 0
                    for j in range(3*k)] for i in range(3*k)]
            out[0][0] = 1
            return out
        X,Y = random_test(M,d),random_test(N,e)
        K = product_table(M,N,False)
        # Pivot labels into block order after taking the ordinary product.
        order = [(i*d+a)*(3*e)+j*e+b
                 for i,j,a,b in product(range(3),range(3),range(d),range(e))]
        Z = product_table(X,Y,False)
        T = [[Z[u][v] for v in order] for u in order]
        assert ratio(K,T,d*e)==ratio(M,X,d)*ratio(N,Y,e)
        # Summing block rows and columns implements the amplified functional.
        W = block_scale(M,X,d)
        F = [[sum(W[i*d+a][j*d+b] for i,j in product(range(3),repeat=2))
              for b in range(d)] for a in range(d)]
        assert rank(F)<=rank(W)
        big = [[0]*(9*d) for _ in range(9*d)]
        for i,j,a,b in product(range(3),range(3),range(d),range(d)):
            big[4*d*i+a][4*d*j+b] = X[d*i+a][d*j+b]
        lifted = block_scale(M,big,3*d)
        collapse = [[sum(lifted[3*d*i+a][3*d*j+b] for i,j in product(range(3),repeat=2))
                     for b in range(3*d)] for a in range(3*d)]
        assert collapse==W and rank(big)==rank(X)
        tests += 1
    return dict(seed=8013,product_tests=tests)


def ordered():
    def certificate(labels,edges):
        n = len(labels)
        cols = []
        for j,x in enumerate(labels):
            prior = {labels[i] for i in range(j) if (i,j) in edges}
            assert len(prior)<=1 and x not in prior
            if prior:
                p, = prior
                cols.append((Q(-p,x-p),Q(1,x-p)))
            else:
                cols.append((Q(1),Q(0)))
        for j,x in enumerate(labels):
            assert dot((1,x),cols[j])==1
        for i,j in edges:
            assert i<j and dot((1,labels[i]),cols[j])==0
        return len(edges)
    cycles = shifts = 0
    for n in range(4,42):
        labels = list(range(n))
        labels[-2] = 0
        edges = {(i,i+1) for i in range(n-1)}|{(0,n-1)}
        assert certificate(labels,edges)==n
        cycles += 1
    for m in range(3,14):
        ids = list(combinations(range(m),2))
        edges = {(i,j) for i,p in enumerate(ids) for j,z in enumerate(ids) if p[1]==z[0]}
        assert certificate([u[1] for u in ids],edges)==comb(m,3)
        shifts += 1
    return dict(cycles=cycles,shifts=shifts)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(cycles=cycles(),quadratic=quadratic(),parity=parity(),
                          masks=masks(),ordered=ordered()),indent=2))
