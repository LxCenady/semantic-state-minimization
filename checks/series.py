"""Exact tail ranks by a disjoint union of individual score automata."""
from math import gcd

from locality import Derivatives


def automata(alphabet,ds):
    """Disjoint union, then merge equivalent scalar Moore states."""
    delta,values,starts = [],[],[]
    for D in ds:
        f = Derivatives((D,))
        offset = len(values)
        states = [f.initial]
        ids = {f.initial:offset}
        starts.append(offset)
        for s in states:
            values.append(f.output(s)[0])
            row = []
            for x in alphabet:
                t = f.step(s,x)
                if t not in ids:
                    ids[t] = offset+len(states)
                    states.append(t)
                row.append(ids[t])
            delta.append(tuple(row))
    ids = {}
    part = [ids.setdefault(v,len(ids)) for v in values]
    while True:
        last = len(ids)
        ids = {}
        part = [ids.setdefault((p,tuple(part[t] for t in row)),len(ids))
                for p,row in zip(part,delta,strict=True)]
        if last==len(ids):
            break
    target,final = zip(*ids)
    assert tuple(target)==tuple(range(len(ids)))
    labels = [0]*len(ids)
    for v,p in zip(values,part,strict=True):
        labels[p] = v
    return (len(values),tuple(zip(*final)),tuple(labels),tuple(part[s] for s in starts))


def primitive(v):
    d = gcd(*v.values())
    if d>1:
        return {i:a//d for i,a in v.items()}
    return v


class Span:
    """Fraction-free row reduction. Keep the original independent vectors."""
    def __init__(self):
        self.basis = {}
        self.vectors = []

    def add(self,v):
        a = {i:x for i,x in enumerate(v) if x}
        while a:
            i = min(a)
            b = self.basis.get(i)
            if b is None:
                self.basis[i] = primitive(a)
                self.vectors.append(v)
                return True
            m,n = b[i],a[i]
            d = gcd(m,n)
            m,n = m//d,n//d
            if m<0:
                m,n = -m,-n
            if m!=1:
                a = {j:x*m for j,x in a.items()}
            for j,x in b.items():
                y = a.get(j,0)-x*n
                if y:
                    a[j] = y
                else:
                    a.pop(j,None)
            if a and max(m,abs(n))>=64:
                a = primitive(a)
        return False


def push(column,targets):
    return tuple(column[i] for i in targets)


def reachable(edges,terminal):
    W = Span()
    W.add(terminal)
    for v in W.vectors:
        for t in edges:
            W.add(push(v,t))
    return W


def advance(W,edges):
    U = Span()
    for w in W.vectors:
        for t in edges:
            U.add(push(w,t))
    return U


def image(W,starts,choice=False):
    output = Span()
    for w in W.vectors:
        bias = w[starts[0]] if choice else 0
        output.add(tuple(w[i]-bias for i in starts))
    return output


def sequence(alphabet,ds,queries=None):
    original,edges,terminal,starts = automata(alphabet,ds)
    if queries is None:
        queries = {"full":(range(len(ds)),False)}
    tables = {key:(tuple(starts[i] for i in indices),choice)
              for key,(indices,choice) in queries.items()}
    series = {key:[] for key in queries}
    W = reachable(edges,terminal)
    dims = [len(W.vectors)]
    while True:
        U = advance(W,edges)
        dims.append(len(U.vectors))
        for key,(J,mode) in tables.items():
            series[key].append(len(image(U,J,mode).vectors))
        if len(W.vectors)==len(U.vectors):
            break
        W = U
    return dict(original=original,merged=len(terminal),dims=dims,ranks=series)
