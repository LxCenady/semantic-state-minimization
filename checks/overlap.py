"""Independent controller for token gains via incomplete word matches.

Each live proper prefix carries the opportunity cost of committing to it.
No second copy of the dynamic program and no last-letter window are stored.
"""
from fractions import Fraction as Q


def matching(alphabet,D):
    # Read from the opposite end relative to the reference code.
    reverse = [v[::-1] for v in D]
    target = set(reverse)
    internal = {t[:i] for t in target for i in range(1,len(t))}
    start = frozenset([((),0)])
    states = [start]
    ids = {start:0}
    out,edge = [],[]
    for active in states:
        dest,inc = [],[]
        for x in alphabet:
            candidates = [(u+(x,),cost) for u,cost in active]
            d = max([0]+[len(v)-1-cost for v,cost in candidates if v in target])
            t = frozenset([((),0)]+[(v,cost+d) for v,cost in candidates if v in internal])
            if t not in ids:
                ids[t] = len(states)
                states.append(t)
            dest.append(ids[t])
            inc.append(d)
        edge.append(dest)
        out.append(inc)
    return edge,out


def combined(alphabet,ds):
    initial = []
    edges,terminal = [],[]
    for D in ds:
        delta,inc = matching(alphabet,D)
        pos = len(edges)
        initial.append(pos)
        terminal.extend(inc)
        edges.extend(tuple(pos+t for t in row) for row in delta)
    return tuple(initial),tuple(zip(*edges)),tuple(zip(*terminal))


class Space:
    """Sparse elimination with exact normalized pivots."""
    def __init__(self):
        self.pivots = {}
        self.words = []

    def add(self,v):
        row = {i:x for i,x in enumerate(v) if x}
        while row:
            i = min(row)
            u = row.pop(i)
            if i not in self.pivots:
                if u==-1:
                    row = {j:-a for j,a in row.items()}
                elif u!=1:
                    row = {j:(a//u if a%u==0 else Q(a)/u) for j,a in row.items()}
                self.pivots[i] = row
                self.words.append(v)
                break
            for j,a in self.pivots[i].items():
                c = row.get(j,0)-u*a
                if c:
                    row[j] = int(c) if c.denominator==1 else c
                elif j in row:
                    del row[j]


def centered(alphabet,ds):
    """Work with differences to each separate initial state."""
    I,E,F = combined(alphabet,ds)
    links = [[] for e in E]
    states = []
    for s,end in zip(I,I[1:]+(len(F[0]),),strict=True):
        for t in range(s+1,end):
            states.append((t,s))
            for x,e in enumerate(E):
                links[x].append((e[t],e[s]))
    ids = {u:i+1 for i,(u,_) in enumerate(states)}
    edges = [tuple((ids.get(t,0),ids.get(s,0)) for t,s in l) for l in links]
    starts = [tuple(ids.get(e[i],0) for i in I) for e in E]
    terminal = [(0,)+tuple(v[t]-v[s] for t,s in states) for v in F]
    return starts,edges,terminal


def audit(alphabet,ds,queries):
    starts,edges,terminal = centered(alphabet,ds)
    def prepend(v,t):
        return (0,)+tuple(v[i]-v[j] for i,j in t)
    W = Space()
    for o in terminal:
        W.add(o)
    for v in W.words:
        for t in edges:
            W.add(prepend(v,t))
    dims = []
    ranks = {key:[] for key in queries}
    while True:
        dims.append(len(W.words))
        for key,(idx,choice) in queries.items():
            dst = Space()
            for v in W.words:
                for T in starts:
                    start = v[T[idx[0]]] if choice else 0
                    dst.add(tuple(v[T[j]]-start for j in idx))
            ranks[key].append(len(dst.words))
        V = Space()
        for v in W.words:
            for t in edges:
                V.add(prepend(v,t))
        if len(V.words)==len(W.words):
            break
        W = V
    return dict(dims=dims,ranks=ranks)
