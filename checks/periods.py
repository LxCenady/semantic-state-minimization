"""Exact one-extra-coordinate test on connected, nonzero strict factors.

All routines use rational arithmetic. The positive-input algorithm is
polynomial. The sign-only branch enumerates bounded integer lifts.
"""
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import floor,prod
from typing import NamedTuple

from amplify import cycle_lift


class Tree(NamedTuple):
    rows: tuple
    cols: tuple
    labels: dict
    lengths: dict


class Heights(NamedTuple):
    exponent: dict
    cost: Q
    rows: tuple
    cols: tuple


class Plan(NamedTuple):
    d: int
    beta: Q
    trees: tuple
    heights: tuple

    def row(self,indices):
        return self._side(indices,0)

    def column(self,indices):
        return self._side(indices,1)

    def _side(self,indices,side):
        h = floor((self.d+1)*sum(t[2+side][i] for t,i in zip(self.heights,indices,strict=True)))
        scale = prod(t[side][i] for t,i in zip(self.trees,indices,strict=True))
        return frame(self.d,self.beta,h,side,scale)


@lru_cache(maxsize=4096)
def frame(d,beta,h,side,scale=Q(1)):
    """Rows and columns are both returned as lists of d vectors of length d+1."""
    rounds,j = divmod(h,d+1)
    scalar = scale*Q(beta)**(-rounds if side else rounds)
    lift = sequence(d,Q(beta))
    return tuple(tuple(scalar*v for v in vector) for vector in lift[side][j])


@lru_cache(maxsize=256)
def sequence(d,beta):
    return cycle_lift(d+1,1/beta,d)


def normalize(M):
    n,m = len(M),len(M[0])
    assert n and m and all(len(row)==m for row in M)
    known = {(i,j):Q(a) for i,row in enumerate(M) for j,a in enumerate(row) if a is not None}
    if not all(known.values()):
        raise ValueError("A known zero is outside the nonzero-product theorem.")
    adj = [[] for _ in range(n+m)]
    for (i,j),a in known.items():
        adj[i].append((j+n,a))
        adj[j+n].append((i,a))
    scales = [None]*(n+m)
    scales[0] = Q(1)
    path = {0:frozenset([0])}
    q = deque([0])
    tree = set()
    while q:
        x = q.popleft()
        for y,a in adj[x]:
            if scales[y] is None:
                scales[y] = a/scales[x]
                path[y] = path[x]|{y}
                tree.add((min(x,y),max(x,y)-n))
                q.append(y)
    if not all(scales):
        raise ValueError("A factor must be connected after removing empty vertices.")
    labels = {(i,j):v/(scales[i]*scales[n+j]) for (i,j),v in known.items()}
    assert all(labels[e]==1 for e in tree)
    lengths = {}
    for i,j in known.keys()-tree:
        steps = 1+len(path[i]^path[n+j])
        assert steps>=4 and steps%2==0
        lengths[i,j] = steps//2
    return Tree(tuple(scales[:n]),tuple(scales[n:]),labels,dict(sorted(lengths.items())))


def root(a,p):
    """Exact positive integer p-th root if one exists."""
    assert a>=1 and p>=1
    lo,hi = 1,1<<((a.bit_length()+p-1)//p)
    while lo<=hi:
        u = (lo+hi)//2
        v = u**p
        if v==a:
            return u
        if v<a:
            lo = u+1
        else:
            hi = u-1
    return None


def generators(g,length,D):
    # The generator may be inverted so the chosen exponent is positive.
    g = Q(g)
    for p in range(1,length//D+1):
        x = root(abs(g.numerator),p)
        y = root(g.denominator,p)
        if x and y:
            for v in (Q(x,y),Q(-x,y)):
                if v!=1 and v**p==g:
                    yield v


def arcs(exponents,m):
    by_col = [[] for _ in range(m)]
    for (i,j),a in exponents.items():
        by_col[j].append((i,a))
    return [(i,k,b-a) for col in by_col for i,a in col for k,b in col if i!=k]


def distances(n,edges,cost):
    """Difference constraints with integral distances at a common scale."""
    u,v = cost.numerator,cost.denominator
    z = [0]*n
    for _ in range(n):
        changed = False
        for i,j,a in edges:
            t = z[i]+a*v+u
            if z[j]>t:
                z[j] = t
                changed = True
        if not changed:
            return tuple(Q(t,v) for t in z)
    return None


@lru_cache(maxsize=256)
def means(n,D):
    return sorted({Q(k,j) for j in range(1,n+1) for k in range(j//D+1)})


def price(n,m,exponents,D):
    # Only costs <=1/D are relevant. Any nonzero minimum is attained
    # on a cycle with at most n row steps, with an integer numerator.
    edges = arcs(exponents,m)
    candidates = means(n,D)
    lo,hi = 0,len(candidates)
    best = None
    while lo<hi:
        j = (lo+hi)//2
        v = candidates[j]
        z = distances(n,edges,v)
        if z is None:
            lo = j+1
        else:
            hi = j
            best = v,z
    if best is None:
        return None
    v,z = best
    lows = [None]*m
    for (i,j),k in exponents.items():
        if lows[j] is None or z[i]-k<lows[j]:
            lows[j] = z[i]-k
    assert all(lows[j]<=z[i]-k<=lows[j]+v for (i,j),k in exponents.items())
    return Heights(exponents,v,z,tuple(lows))


def cheapest(tree,beta,D):
    free = {}
    for e,length in tree.lengths.items():
        a = length//D
        free[e] = tuple(k for k in range(-a,a+1) if beta**k==tree.labels[e])
        if not free[e]:
            return None
    best = None
    for values in product(*free.values()):
        k = dict.fromkeys(tree.labels,0)
        k.update(zip(free,values,strict=True))
        trial = price(len(tree.rows),len(tree.cols),k,D)
        if trial and (best is None or trial.cost<best.cost):
            best = trial
            if best.cost==0:
                break
    return best


def one_extra(matrices,d=1):
    """Return factors for width d+1 or None. Require two active factors."""
    assert d>=1
    trees = tuple(map(normalize,matrices))
    active = [t for t in trees if any(a!=1 for a in t.labels.values())]
    if len(active)<2:
        raise ValueError("The converse here requires at least two active factors.")
    D = d+1
    a,len0 = min(((t.labels[e],l) for t in active for e,l in t.lengths.items()
                  if t.labels[e]!=1),key=lambda p:p[1])
    for beta in dict.fromkeys(generators(a,len0,D)):
        choices = []
        cost = Q(0)
        for t in trees:
            w = cheapest(t,beta,D)
            if w is None or cost+w.cost>Q(1,D):
                break
            choices.append(w)
            cost += w.cost
        else:
            return Plan(d,beta,trees,tuple(choices))
    return None


def signed_incidence(n,edges):
    A = [[None]*len(edges) for _ in range(n)]
    for j,(u,v) in enumerate(edges):
        assert 0<=u<v<n
        A[u][j],A[v][j] = 1,-1
    return A
