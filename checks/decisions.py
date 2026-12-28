"""Exact winner/value compilation for small strongly connected machines.

The reference implementation lists simple cycles for transparency.
The circulation and potential formulations in the note avoid that enumeration.
"""
from fractions import Fraction as Q
from itertools import combinations

from ranks import Menu,dot,echelon,integer_ray
from sideinfo import Machine,compile_plan,decode,sub


def simple_cycles(M):
    for p in M.states:
        stack = [(p,(),{p})]
        while stack:
            u,w,seen = stack.pop()
            for a,t in enumerate(M.nxt[u]):
                if t==p:
                    yield p,w+(a,)
                elif t>p and t not in seen:
                    stack.append((t,w+(a,),seen|{t}))


def mixture(forms,target):
    """A probability vector whose average dominates the target on cycles."""
    n = len(forms)
    if target in forms:
        return tuple(int(row==target) for row in forms)
    rows = [tuple(int(j==i) for j in range(n)) for i in range(n)]
    rows += [tuple(v[i]-s for v in forms) for i,s in enumerate(target)]
    for eqs in combinations(rows,n-1):
        mat,pivots = echelon([(1,)*(n+1)]+[v+(0,) for v in eqs],n)
        if len(pivots)==n:
            x = tuple(v[-1] for v in mat)
            if all(dot(x,v)>=0 for v in rows):
                return x
    raise AssertionError("no dominating mixture")


def penalty(M,E,i,weights):
    """Shortest path potentials turn a cycle-nonnegative gap into a monotone gap."""
    cost = [[dot(weights,[v[j] for j in E])-v[i] for v in row] for row in M.weight]
    dist = [None]*len(M.states)
    dist[0] = 0
    for _ in M.states:
        for p in M.states:
            if dist[p] is not None:
                for a,t in enumerate(M.nxt[p]):
                    c = dist[p]+cost[p][a]
                    if dist[t] is None or c<dist[t]:
                        dist[t] = c
    assert dist[0]==0 and None not in dist
    inc = [[cost[p][a]+dist[p]-dist[t] for a,t in enumerate(row)]
           for p,row in enumerate(M.nxt)]
    assert min(min(row) for row in inc)>=0
    return weights,dist,inc,-min(dist)


def counts(M,w,p=0):
    b = len(M.alphabet)
    x = [0]*(len(M.states)*b)
    for a in w:
        x[p*b+a] += 1
        p = M.nxt[p][a]
    return p,tuple(x)


def euler(M,x):
    """Spell a positive integral circulation as a single closed input."""
    rest = list(x)
    b = len(M.alphabet)
    stack = [(0,None)]
    w = []
    while stack:
        p,a = stack[-1]
        t = next((i for i in M.alphabet if rest[p*b+i]),None)
        if t is None:
            stack.pop()
            if a is not None:
                w.append(a)
        else:
            rest[p*b+t] -= 1
            stack.append((M.nxt[p][t],t))
    result = tuple(reversed(w))
    assert not any(rest) and counts(M,result)==(0,tuple(x))
    return result


def answer(v):
    return max(v),frozenset(i for i,x in enumerate(v) if x==max(v))


class Tournament:
    def __init__(self,M):
        M.shortest()
        self.M = M
        self.cycles = list(simple_cycles(M))
        table = tuple(zip(*(M.run(w,p)[1] for p,w in self.cycles)))
        menu = self.menu = Menu(table)
        self.rays = {i:t for i,t in menu.exposed(menu.all).values()}
        self.E = tuple(self.rays)
        forms = tuple(menu.weights[i] for i in self.E)
        self.corrections = [penalty(M,self.E,i,mixture(forms,v))
                            for i,v in enumerate(menu.weights)]

    def target(self,mode):
        assert mode in ("choice","value")
        ref = self.E[0]
        def choose(v):
            return tuple(v[i]-(v[ref] if mode=="choice" else 0) for i in self.E)
        return Machine(self.M.nxt,[[choose(v) for v in row] for row in self.M.weight])

    def compile(self,mode,K,N):
        P = self.target(mode)
        return mode,P,compile_plan(P,K,N)

    def encode(self,plan,w):
        _,P,raw = plan
        p = 0
        z = [0]*len(self.corrections)
        res = [0]*P.width
        for a in w:
            for i,(_,_,inc,cap) in enumerate(self.corrections):
                if z[i] is not None:
                    z[i] += inc[p][a]
                    if z[i]>cap:
                        z[i] = None
            for j,(form,scale,kind,bound,mod,pot) in enumerate(raw[-1]):
                res[j] = (res[j]+dot(form,P.weight[p][a]))%mod
            p = P.nxt[p][a]
        return p,tuple(z),tuple(res)

    def read(self,plan,state,hist):
        p,z,res = state
        mode,P,raw = plan
        scores = decode(P,raw,res,hist)
        available = {i:dot(weights,scores)-dist[p]-z[i]
                     for i,(weights,dist,_,_) in enumerate(self.corrections)
                     if z[i] is not None}
        best = max(available.values())
        if mode=="value":
            return best
        return frozenset(i for i,v in available.items() if v==best)

    def tie(self,delta):
        """A positive circulation maximizing two actions of different slopes."""
        i = min(self.E,key=delta.__getitem__)
        j = max(self.E,key=delta.__getitem__)
        assert delta[i]!=delta[j]
        x,y = self.rays[i],self.rays[j]
        for p,q in combinations(self.E,2):
            if delta[p]==delta[q]:
                continue
            diff = sub(self.menu.weights[p],self.menu.weights[q])
            u,v = dot(x,diff),dot(y,diff)
            if u*v<0:
                w = integer_ray([abs(v)*a+abs(u)*b for a,b in zip(x,y,strict=True)])
                if {p,q}<=self.menu.optimal(w)[1]:
                    return w
        raise AssertionError("missing crossing")

    def separate(self,x,y,mode):
        """Given loops at state zero, distinguish their doubles by a real suffix."""
        M = self.M
        u,v = M.run(x),M.run(y)
        assert u[0]==v[0]==0
        delta = sub(u[1],v[1])
        if mode=="choice":
            w = self.tie(delta)
        else:
            assert mode=="value"
            w = self.rays[next(i for i in self.E if delta[i])]
        edges = [counts(M,word,p)[1] for p,word in self.cycles]
        circ = [dot(w,col) for col in zip(*edges)]
        assert min(circ)>0
        need = [a+b for a,b in zip(counts(M,x)[1],counts(M,y)[1],strict=True)]
        mult = max(a//b for a,b in zip(need,circ,strict=True))+1
        if mode=="value":
            mult = max(mult,1+2*max(map(abs,delta)))
        suffix = euler(M,[int(mult*a-b) for a,b in zip(circ,need,strict=True)])
        A,B = [answer(M.run(2*s+suffix)[1]) for s in (x,y)]
        assert A[0]!=B[0] if mode=="value" else A[1].isdisjoint(B[1])
        return suffix
