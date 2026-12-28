"""Ranks for every short-factor threshold of a weighted machine.

One normalization of its weights serves every window size. A directed
pair graph is only needed for the exponent of full-size counters.
"""
from fractions import Fraction as Q

from ranks import echelon
from sideinfo import partitions,sub


def components(graph):
    """Strong components. Both passes are iterative."""
    rev = [[] for x in graph]
    for x,out in enumerate(graph):
        for y in out:
            rev[y].append(x)
    order = []
    todo = list(range(len(graph)))
    seen = [False]*len(graph)
    while todo:
        x = todo.pop()
        if x<0:
            order.append(~x)
        elif not seen[x]:
            seen[x] = True
            todo.append(~x)
            todo.extend(graph[x])
    ids = [-1]*len(graph)
    for x in reversed(order):
        if ids[x]==-1:
            todo.append(x)
            while todo:
                y = todo.pop()
                if ids[y]==-1:
                    ids[y] = x
                    todo.extend(rev[y])
    return ids


class Forest:
    def __init__(self,n,d):
        self.parent = list(range(n))
        self.size = [1]*n
        self.bias = [(0,)*d]*n
        self.pivots = {}

    def root(self,x):
        v = [0]*len(self.bias[x])
        while x!=self.parent[x]:
            for i,a in enumerate(self.bias[x]):
                v[i] += a
            x = self.parent[x]
        return x,v

    def insert(self,x,y,w):
        """Enforce z(x)-z(y)=w on forest edges and collect all cycle defects."""
        x,u = self.root(x)
        y,v = self.root(y)
        a = [b-c+d for b,c,d in zip(w,u,v,strict=True)]
        if x!=y:
            if self.size[x]>self.size[y]:
                x,y = y,x
                a = [-t for t in a]
            self.parent[x] = y
            self.size[y] += self.size[x]
            self.bias[x] = a
        elif any(a) and len(self.pivots)<len(a):
            for i,b in self.pivots.items():
                if a[i]:
                    a = [t-a[i]*s for t,s in zip(a,b,strict=True)]
            i = next((i for i,v in enumerate(a) if v),None)
            if i is not None:
                self.pivots[i] = [Q(t)/a[i] for t in a]


def hard_rank(M):
    n = len(M.states)
    graph = [[M.nxt[p][a]*n+M.nxt[q][a] for a in M.alphabet]
             for p in M.states for q in M.states]
    classes = components(graph)
    forest = Forest(n*n,M.width)
    for x,out in enumerate(graph):
        p,q = divmod(x,n)
        for a,y in enumerate(out):
            if classes[x]==classes[y]:
                forest.insert(x,y,sub(M.weight[p][a],M.weight[q][a]))
    return len(forest.pivots)


def centered(M):
    """Make the sum of the outgoing weights independent of the state."""
    n,b = len(M.states),len(M.alphabet)
    # Omit the potential at 0, include the common sum as the final unknown.
    a = []
    for p in M.states:
        c = [0]*n
        c[p] += b
        for x in M.alphabet:
            c[M.nxt[p][x]] -= 1
        a.append(c[1:]+[1]+[sum(row) for row in zip(*M.weight[p])])
    mat,pivots = echelon(a,n)
    assert len(pivots)==n
    z = [[Q(0)]*M.width]+[row[n:] for row in mat[:-1]]
    out = [[sub(M.weight[p][x],sub(z[p],z[M.nxt[p][x]])) for x in M.alphabet]
           for p in M.states]
    assert all([sum(col) for col in zip(*row)]==mat[-1][n:] for row in out)
    return out


def filtration(M):
    """Return h and (r_1, ..., r_{j+1}), j the partition stabilization depth."""
    g = centered(M)
    parts = list(partitions(M))
    assert len(parts)<=len(M.states)
    dims = []
    # From the finest partition to the coarsest, join only representatives.
    forest = Forest(1,M.width)
    prev = tuple(M.states)
    for cur in reversed(parts):
        for p,q in enumerate(cur):
            if prev[p]==p and p!=q:
                for x in list(M.alphabet)[1:]:
                    forest.insert(0,0,sub(g[p][x],g[q][x]))
        dims.append(len(forest.pivots))
        prev = cur
    return hard_rank(M),tuple(reversed(dims))
