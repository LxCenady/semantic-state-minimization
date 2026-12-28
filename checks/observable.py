"""Finite experiments and exact equivalence in a controlled normalized recurrence.

One homogeneous matrix per legal step, rational numerator/denominator read rows.
The solver retains actual paths. It assumes the stated domain is invariant and
every requested denominator is positive on it.
"""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb


def row(v):
    return tuple(map(Q,v))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def right(v,H):
    return tuple(dot(v,c) for c in zip(*H,strict=True))


def affine(A,b):
    n = len(b)
    assert all(len(a)==n for a in A) and len(A)==n
    return tuple(row((*a,u)) for a,u in zip(A,b,strict=True))+(row([0]*n+[1]),)


def scalar(n,g,b):
    return affine([[g*int(i==j) for i in range(n)] for j in range(n)],b)


def step(H,x):
    y = (*x,1)
    return tuple(dot(a,y) for a in H[:-1])


def skew(u,v):
    return tuple(u[i]*v[j]-u[j]*v[i] for i,j in combinations(range(len(u)),2))


def obs(u,v,x):
    y = (*x,1)
    d = dot(v,y)
    assert d>0
    return dot(u,y)/d


class Span:
    """Rational independence test, optionally followed by a null direction."""
    def __init__(self):
        self.B = {}

    def add(self,v):
        v = list(v)
        for i,w in self.B.items():
            a = v[i]
            if a:
                v = [x-a*y for x,y in zip(v,w,strict=True)]
        j = next((j for j,x in enumerate(v) if x),None)
        if j is None:
            return False
        self.B[j] = tuple(Q(x)/v[j] for x in v)
        return True

    def null(self,n):
        j = next((i for i in range(n) if i not in self.B),None)
        if j is None:
            return None
        a = [Q(int(i==j)) for i in range(n)]
        for i,w in reversed(self.B.items()):
            a[i] = -dot(a,w)
        assert any(a) and all(dot(a,w)==0 for w in self.B.values())
        return tuple(a)


def normal(u,v,x):
    y = (*x,1)
    h,k = dot(u,y),dot(v,y)
    return tuple(a*k-b*h for a,b in zip(u[:-1],v[:-1],strict=True))


class Tests:
    """edges are (source, target, matrix). Step indices name the instructions."""
    def __init__(self,d,reads,edges):
        self.d,self.reads,self.edges = d,reads,edges
        self.back = [[] for _ in reads]
        self.out = [[] for _ in reads]
        for i,(p,q,H) in enumerate(edges):
            self.back[q].append(i)
            self.out[p].append(i)
            assert len(H)==d+1 and H[-1]==row([0]*d+[1])
        self.bases = [Span() for _ in reads]
        self.paths = [[] for _ in reads]
        todo = deque()
        for p,items in enumerate(reads):
            for j,(u,v) in enumerate(items):
                assert len(u)==len(v)==d+1
                todo.append((p,(),j,row(u),row(v)))
        while todo:
            p,w,j,u,v = todo.popleft()
            if not self.bases[p].add(skew(u,v)):
                continue
            self.paths[p].append((w,j,u,v))
            for i in self.back[p]:
                a,_,H = edges[i]
                todo.append((a,(i,)+w,j,right(u,H),right(v,H)))
        self.size = sum(map(len,self.paths))
        self.depth = max((len(w) for group in self.paths for w,*_ in group),default=0)
        assert self.size<=len(reads)*comb(d+1,2)
        assert self.depth<max(1,self.size)

    def signature(self,p,x):
        return tuple(obs(u,v,x) for _,_,u,v in self.paths[p])

    def witness(self,p,x,y):
        return next(((w,j) for w,j,u,v in self.paths[p] if obs(u,v,x)!=obs(u,v,y)),None)

    def execute(self,p,w,j,x):
        for i in w:
            s,q,H = self.edges[i]
            assert s==p
            x = step(H,x)
            p = q
        u,v = self.reads[p][j]
        return obs(row(u),row(v),x)

    def constraints(self,p,x):
        return [normal(u,v,x) for _,_,u,v in self.paths[p]]

    def rank(self,p,x):
        s = Span()
        for a in self.constraints(p,x):
            s.add(a)
        return len(s.B)

    def generic_rank(self,p):
        """Exact, exponential deterministic grid test for the polynomial minors."""
        best = 0
        for x in product(range(self.d+1),repeat=self.d):
            best = max(best,self.rank(p,x))
            if best==self.d:
                break
        return best

    def corner(self,p,x):
        """Find a representative in the box with few interior coordinates."""
        v = row(x)
        assert all(0<=z<=1 for z in v)
        rows = self.constraints(p,v)
        while True:
            B = Span()
            for a in rows:
                B.add(a)
            for i,t in enumerate(v):
                if t in (0,1):
                    B.add(row(int(i==j) for j in range(self.d)))
            direction = B.null(self.d)
            if direction is None:
                break
            jump = min(((1-a)/b if b>0 else -a/b)
                       for a,b in zip(v,direction,strict=True) if b)
            assert jump>0
            v = tuple(a+jump*b for a,b in zip(v,direction,strict=True))
        assert all(0<=z<=1 for z in v)
        assert self.signature(p,v)==self.signature(p,x)
        assert sum(0<t<1 for t in v)<=self.rank(p,x)
        return v

    def quantize(self,p,x,N):
        return tuple(Q(round(t*N),N) for t in self.corner(p,x))
