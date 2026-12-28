"""Exact rational certificates for strict powers of incomplete tables.

A block factorization consists of two arrays. Each array has a list of d
vectors of length r for each of its row or column labels. Their inner
products on known blocks must give the prescribed scalar times I_d.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from products import rank
from ranks import dot, echelon


def width_step(k,r,d):
    return r*((k+d-1)//d)


def certify_blocks(M,A,B):
    d,r = len(A[0]),len(A[0][0])
    assert len(A)==len(M) and len(B)==len(M[0])
    assert all(len(t)==d and all(len(v)==r for v in t) for t in A+B)
    for i,row in enumerate(M):
        for j,c in enumerate(row):
            if c is None:
                continue
            for u,v in product(range(d),repeat=2):
                assert dot(A[i][u],B[j][v])==(c if u==v else 0)
    return d,r


def extend(A,vecs):
    """Apply one side of the same block certificate to a previous factor."""
    d,r = len(A[0]),len(A[0][0])
    k = len(vecs[0])
    out = []
    for block in A:
        for v in vecs:
            assert len(v)==k
            out.append(tuple(sum(v[g+t]*block[t][j] for t in range(min(d,k-g)))
                             for g in range(0,k,d) for j in range(r)))
    return out


def powers(A,B,n,init=None):
    left,right = init or ([(1,)],[(1,)])
    for _ in range(n):
        left,right = extend(A,left),extend(B,right)
    return left,right


def check_power(M,n,U,V):
    """Visit every required cell directly, independently of the block lift."""
    m,k = len(M),len(M[0])
    assert len(U)==m**n and len(V)==k**n
    def index(v):
        a = 0
        for j in v:
            a = a*k+j
        return a
    count = 0
    for i,I in enumerate(product(range(m),repeat=n)):
        for J in product(*([v for v,c in enumerate(M[u]) if c is not None] for u in I)):
            assert dot(U[i],V[index(J)])==prod(M[x][y] for x,y in zip(I,J))
            count += 1
    return count


def cycle_lift(k,last,d=None):
    """Width d+1 at each size 1 <= d <= k-1 on a full nonzero cycle."""
    assert k>=2 and last
    d = k-1 if d is None else d
    assert 1<=d<k
    base = [[int(i==j or j==d) for j in range(d+1)] for i in range(d)]
    A,B = [],[]
    for i in range(k):
        row = [[Q(c,last) if j<i else Q(c) for j,c in enumerate(r)] for r in base]
        A.append(row)
        # Ignore the changing coordinate, or the last if there is no change.
        cut = min(i,d)
        aug = [r[:cut]+r[cut+1:]+[int(t==j) for j in range(d)]
               for t,r in enumerate(row)]
        inverse,pivots = echelon(aug,d)
        assert len(pivots)==d
        cols = [r[d:] for r in inverse]
        cols.insert(cut,[0]*d)
        B.append(list(zip(*cols)))
    return A,B


def cycle_power(k,last,n):
    """Avoid rounding a partial group up to the full dimension."""
    U,V = [(1,)],[(1,)]
    for _ in range(n):
        width = len(U[0])
        cut = width-width%(k-1)
        def side(X,j):
            groups = []
            if cut:
                groups.append(extend(cycle_lift(k,last)[j],[v[:cut] for v in X]))
            if cut<width:
                groups.append(extend(cycle_lift(k,last,width-cut)[j],[v[cut:] for v in X]))
            return [sum(parts,()) for parts in zip(*groups,strict=True)]
        U,V = side(U,0),side(V,1)
        assert len(U[0])==width+(width+k-2)//(k-1)
    return U,V


def irrational_table():
    return [[1,0,0,None,1],[0,1,0,0,None],[0,0,1,1,-1],
            [None,1,0,2,0],[1,1,None,0,1]]


def quadratic_lift(d):
    """Width 3d plus one for odd d. The last scalar, if present, uses 1."""
    assert d>=1
    r = 3*d+(d%2)
    X = [[0]*d for _ in range(d)]
    for i in range(0,d-1,2):
        X[i][i+1],X[i+1][i] = 2,1
    if d%2:
        X[-1][-1] = 1
    U = [[tuple(int(j==d*i+v) for j in range(r)) for v in range(d)] for i in range(3)]
    left,right = U.copy(),U.copy()
    a,b,c,e = [],[],[],[]
    for v in range(d):
        I = [int(v==j) for j in range(d)]
        Z = [0]*d
        unit = [int(v==d-1)] if d%2 else []
        zero = [0]*(d%2)
        Y = [row[v] for row in X]
        a.append(X[v]+I+Z+unit)
        b.append(I+I+[-x for x in X[v]]+zero)
        c.append(Y+Z+I+unit)
        e.append(I+[-x for x in Y]+[-x for x in I]+zero)
    return left+[a,b],right+[c,e]


def rays():
    """Select a parity configuration by searching among 24 small integer rays."""
    vs = [v for v in product((0,1,-1),repeat=4)
          if next((x for x in v if x),0)==1 and v.count(0)!=1]
    bases = [set(t) for t in combinations(range(len(vs)),4)
             if all(dot(vs[i],vs[j])==0 for i,j in combinations(t,2))]
    assert len(bases)==len(vs)==24
    def pick(start,path,used,twice):
        if len(path)==9:
            if used==twice:
                yield path
            return
        for j in range(start,len(bases)):
            b = bases[j]
            if twice&b or len(used|b)>18:
                continue
            yield from pick(j+1,path+[j],used|b,twice|(used&b))
    solution = next(pick(0,[],set(),set()))
    ids = sorted(set.union(*(bases[j] for j in solution)))
    V = [vs[i] for i in ids]
    incidence = [sorted(ids.index(i) for i in bases[j]) for j in solution]
    assert len(V)==18 and all(sum(i in t for t in incidence)==2 for i in range(18))
    gram = [[dot(u,v) for v in V] for u in V]
    M = [[1 if i==j else (None if c==0 else 0) for j,c in enumerate(r)]
         for i,r in enumerate(gram)]
    A = [[tuple(int(h==k) for k in range(9))
          for h,b in enumerate(incidence) if i in b] for i in range(18)]
    return M,A,gram,incidence


def block_scale(M,T,d):
    assert len(T)==len(M)*d and all(len(v)==len(M[0])*d for v in T)
    assert all(M[i//d][j//d] is not None or not x
               for i,v in enumerate(T) for j,x in enumerate(v))
    return [[x*(M[i//d][j//d] or 0) for j,x in enumerate(v)]
            for i,v in enumerate(T)]


def ratio(M,T,d=1):
    return Q(rank(block_scale(M,T,d)),rank(T))
