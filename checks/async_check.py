"""Finite checks for the independent-history product bound and a strict example."""
from itertools import product
from collections import deque
import json


def cases():
    items = tuple(product(range(3),repeat=2))
    moves = list(product(range(2),items))
    start = ((None,None),("blank",))
    seen = {start}
    queue = [start]
    for actual,code in queue:
        if code[0]=="blank":
            y = [None,None]
        elif code[0]=="first":
            _,i,(c,a) = code
            y = [None,None]
            y[i] = c,(a+1)%3
        else:
            _,c,d,j = code
            y = [(c,j),(d,j)]
        for t,v in zip(actual,y,strict=True):
            assert (v is None if t is None else v[0]==t[0] and v[1]!=t[1])
        for key,value in moves:
            nxt = list(actual)
            if nxt[key] is None:
                nxt[key] = value
            z = code
            if code[0]=="blank":
                z = ("first",key,value)
            elif code[0]=="first" and key!=code[1]:
                a,b = [code[2],value] if key else [value,code[2]]
                j = min(k for k in range(3) if k not in (a[1],b[1]))
                z = "both",a[0],b[0],j
            target = (tuple(nxt),z)
            if target not in seen:
                seen.add(target)
                queue.append(target)
    # For j=2 to be selected we can forbid both 0 and 1.
    size = len({v for _,v in seen})
    assert size==46 and size<7**2
    return dict(codes=size,joint_pairs=len(seen),edges=len(seen)*len(moves))


def graph(n,m):
    """Each letter writes one new coordinate. The third field is a scratch label."""
    start = (0,0,0)
    moves = [(i,x) for i,k in enumerate([n,m]) for x in range(k)]
    def step(s,e):
        x,y,z = s
        i,a = e
        return (x,a,(x+a+1)%3) if i else (a,y,(a+y)%2)
    edges = {}
    todo = [start]
    for u in todo:
        if u in edges:
            continue
        edges[u] = {e:step(u,e) for e in moves}
        todo.extend(edges[u].values())
    def closure(u):
        seen = {u}
        todo = deque([u])
        while todo:
            s = todo.popleft()
            for x in range(n):
                q = edges[s][0,x]
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
        return frozenset(seen)
    reachable = {u:closure(u) for u in edges}
    sink = {a for a in reachable.values() if all(reachable[u]==a for u in a)}
    rep = sorted(min(a) for a in sink)
    assert all(len(a)>=n for a in sink)
    def pad(u):
        return min(i for i,x in enumerate(rep) if x in reachable[u])
    s = pad(start)
    assert rep[s][1]==0
    for a in rep:
        for x in range(m):
            t = pad(edges[a][1,x])
            assert rep[t][1]==x
    assert len(rep)==m and len(edges)>=n*len(rep)
    return dict(n=n,m=m,joint=len(edges),sinks=len(sink),smallest=min(map(len,sink)))


if __name__=="__main__":
    assert __debug__
    rows = [graph(n,m) for n,m in [(2,2),(3,5),(4,7),(9,8)]]
    print(json.dumps(dict(counterexample=cases(),reductions=rows),indent=2))
