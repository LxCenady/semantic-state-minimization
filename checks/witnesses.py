"""Exact small-instance checks for reordered outputs. Pure Python 3.10+."""
from itertools import permutations
import json

def layout(f):
    live = frozenset(x for w in f for x in w)
    edges = set()
    for x, y in permutations(live, 2):
        if all((x not in w and y not in w) or (x in w and y in w and w.index(y) == w.index(x)+1)
               for w in f):
            edges.add((x,y))
    return live, frozenset(edges)

def matrix(f):
    live = {x for w in f for x in w}
    p = {x:sum(x in w for w in f) for x in live}
    m = {(x,y):sum(x in w and y in w and w.index(x)<w.index(y) for w in f)
         for x,y in permutations(live,2)}
    r = {x:sum(m[z,x] for z in live if z!=x) for x in live}
    return live, {(x,y) for x,y in m if p[x]==p[y]==m[x,y] and r[y]==r[x]+p[x]}

def blocks(l):
    return len(l[0])-len(l[1])

def family(ws,s):
    return [w for i,w in enumerate(ws) if (s>>i)&1]

def check():
    ws = [w for k in range(1,4) for w in permutations(range(3),k)]
    N = 1<<len(ws)
    tab = [layout(family(ws,s)) for s in range(N)]
    best = [0]*N
    transitions = 0
    worst = {}
    for s in range(N):
        u = tab[s]
        assert matrix(family(ws,s))==u
        best[s]=s.bit_count()
        for i in range(len(ws)):
            if not s>>i&1:
                continue
            t=s^(1<<i)
            transitions+=1
            if tab[t]!=u:
                assert blocks(tab[t])<blocks(u)
            else:
                best[s]=min(best[s],best[t])
        assert best[s]<=blocks(u)
        worst[blocks(u)] = max(worst.get(blocks(u),0),best[s])
    assert all(k==v for k,v in worst.items())
    return dict(families=N, one_row_extensions=transitions, worst_minimum_by_blocks=worst)

def reduction():
    n=3
    pairs=[(2*i,2*i+1) for i in range(n+1)]
    anchor = tuple(x for p in pairs for x in p)
    def row(s):
        return tuple(x for j,p in enumerate(pairs)
                     for x in (reversed(p) if j==0 or (s>>(j-1))&1 else p))
    subsets=range(1,1<<n)
    count=0
    for f in range(1<<len(subsets)):
        sets=family(subsets,f)
        def covers(chosen):
            return all(any(a>>i&1 for a in chosen) for i in range(n))
        if not covers(sets):
            continue
        ws=[anchor]+[row(s) for s in sets]
        target=layout(ws)
        assert not target[1]
        for t in range(1<<len(ws)):
            ok=layout(family(ws,t))==target
            assert ok==(bool(t&1) and covers(family(sets,t>>1)))
            count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(json.dumps({**check(), 'set_cover_subfamilies':reduction()},indent=2))
