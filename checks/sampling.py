"""Exact state counts for retaining the last observation at each selected phase."""
from itertools import product

from sideinfo import factors


def costs(b,p,R,K):
    assert b>=2 and p>=1 and K>=1
    R = tuple(sorted(set(R)))
    assert all(0<=r<p for r in R)
    j = K-1
    no_table = p*b**len(R) if R else 1
    if j>=p:
        return no_table,1,1,1
    hidden = max(sum((t-r)%p>=j for r in R) for t in range(p))
    at_end,d = min((d*b**((p//d)*len({r%d for r in R})),d)
                   for d in range(1,p+1) if p%d==0)
    return no_table,b**hidden,at_end,d


def table_suffix(H,K):
    n = sum(c for w,c in H.items() if len(w)==1)
    j = min(K-1,n)
    if not j:
        return n,()
    last = {w:c for w,c in H.items() if len(w)==j}
    for w,c in H.items():
        if len(w)==j+1:
            last[w[:-1]] -= c
    v, = (w for w,c in last.items() if c)
    assert last[v]==1
    return n,v


def direct(w,p,R):
    return tuple(w[-1-(len(w)-r)%p] if (len(w)-r)%p<len(w) else 0 for r in R)


class Online:
    """The current histogram is available at every update."""
    def __init__(self,p,R,K):
        self.p,self.R,self.K = p,R,K
        self.size = max(sum((t-r)%p>=K-1 for r in R) for t in range(p))
        self.start = (0,)*self.size

    def read(self,state,H):
        n,v = table_suffix(H,self.K)
        old = iter(state)
        def value(r):
            age = (n-r)%self.p
            if age>=self.K-1:
                return next(old)
            return v[-1-age] if age<len(v) else 0
        return tuple(value(r) for r in self.R)

    def step(self,state,H,x):
        n,_ = table_suffix(H,self.K)
        vals = self.read(state,H)
        new = [(x if (n+1-r)%self.p==0 else v) for r,v in zip(self.R,vals,strict=True)
               if (n+1-r)%self.p>=self.K-1]
        return tuple(new)+(0,)*(self.size-len(new))


class Terminal:
    """The updater sees only a letter and its private state."""
    def __init__(self,p,R,K,d):
        self.p,self.R,self.K,self.d = p,R,K,d
        self.classes = sorted({r%d for r in R}) if K<=p else []
        self.start = (0,tuple((0,)*(p//d) for r in self.classes))

    def read(self,state,H):
        n,v = table_suffix(H,self.K)
        if self.K>self.p:
            return tuple(v[-1-(n-r)%self.p] if (n-r)%self.p<len(v) else 0 for r in self.R)
        return tuple(state[1][self.classes.index(r%self.d)][((n-r)%self.p)//self.d]
                     for r in self.R)

    def step(self,state,x):
        pos,old = state
        pos = (pos+1)%self.d
        return pos,tuple(((x,)+v[:-1] if pos==r else v)
                         for v,r in zip(old,self.classes,strict=True))


def family(b,p,K):
    """Every p-letter ending behind an identical table after padding."""
    j = K-1
    zero = (0,)*j
    blocks = list(product(range(b),repeat=p))
    lead = (0,)*((-(p+j)*len(blocks))%p)
    common = None
    for v in blocks:
        w = lead+tuple(x for t in blocks if t!=v for x in zero+t)+zero+v
        assert len(w)%p==0
        counts = factors(w+zero,K)
        if common is None:
            common = counts
        assert counts==common
        yield v,w
