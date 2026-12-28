"""Short, weight-independent probes for bounded approximation by short counts."""
from collections import Counter,deque
from itertools import product

from sideinfo import independent,sub,witness


def together(M,j,spell=False):
    """Ordered pairs with a common j-letter past. Optionally retain that past."""
    cur = {pair:() for pair in product(M.states,repeat=2)}
    for i in range(j):
        nxt = {}
        for (p,q),s in cur.items():
            for a in M.alphabet:
                r = M.nxt[p][a],M.nxt[q][a]
                if r not in nxt:
                    nxt[r] = s+(a,) if spell else ()
        if not spell and nxt.keys()==cur.keys():
            break
        cur = nxt
    return cur


def circuits(M,ctx):
    """Signed fundamental cycles, with inverse traversals on the forest."""
    pred = {x:[] for x in ctx}
    edges = []
    for p,q in ctx:
        for a in M.alphabet:
            x,y,e = (p,q),(M.nxt[p][a],M.nxt[q][a]),(p,q,a)
            pred[x].append((y,e,1))
            pred[y].append((x,e,-1))
            edges.append((x,y,e))
    root_path = {}
    for r in ctx:
        if r in root_path:
            continue
        root_path[r] = ()
        queue = deque([r])
        while queue:
            u = queue.popleft()
            for v,e,s in pred[u]:
                if v not in root_path:
                    root_path[v] = root_path[u]+((e,s),)
                    queue.append(v)
    for x,y,e in edges:
        c = Counter({e:1})
        for f,s in root_path[x]:
            c[f] += s
        for f,s in root_path[y]:
            c[f] -= s
        row = {f:s for f,s in c.items() if s}
        if not row:
            continue
        assert len(row)<=len(ctx) and max(map(abs,row.values()))==1
        vec = [0]*M.width
        for (p,q,a),s in row.items():
            for i,u in enumerate(sub(M.weight[p][a],M.weight[q][a])):
                vec[i] += u*s
        yield tuple(vec),row


def short_basis(M,K):
    ctx = together(M,K-1)
    return list(independent(circuits(M,ctx)))


def probes(M,K):
    route = M.shortest()
    q,j = len(M.states),K-1
    ctx = together(M,j,True)
    for v,c in independent(circuits(M,ctx)):
        z,a,b = witness(M,K,c,ctx)
        end = route[M.run(z)[0]][0]
        x,y = z+a+end,z+b+end
        assert M.run(x)[0]==M.run(y)[0]==0
        assert len(x)==len(y)<=j+2*q*q*(3*j+2*q-1)+q-1
        yield v,x,y
