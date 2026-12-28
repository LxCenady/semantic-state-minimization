"""Exact extra state dimension for segmentation with a free factor histogram.

Input letters are arbitrary hashable objects. Words and dictionaries are
tuples. All single letters are free. A zero-length auxiliary word scores zero.
"""
from collections import Counter,deque
from fractions import Fraction as Q
from itertools import product,combinations

from sideinfo import factors


def menus(alphabet,k,L,spelling=None):
    words = tuple(w for l in range(2,L+1) for w in product(alphabet,repeat=l))
    return tuple(D for j in range(min(k,len(words))+1) for D in combinations(words,j)
                 if spelling is None or sum(map(len,D))<=spelling)


def gain(w,D):
    best = [0]
    for i in range(1,len(w)+1):
        v = best[-1]
        for t in D:
            if len(t)<=i and w[i-len(t):i]==t:
                v = max(v,best[i-len(t)]+len(t)-1)
        best.append(v)
    return best[-1]


def curvature(w,D):
    if len(w)<2:
        return 0
    return gain(w,D)-gain(w[:-1],D)-gain(w[1:],D)+gain(w[1:-1],D)


def statistic(rows,K):
    out = Counter()
    for w in rows:
        out.update(factors(w,K))
    return out


def residual_rows(w):
    """Difference of two equal-length two-row inputs with equal shorter counts."""
    assert len(w)>=2
    return (w,w[1:-1]),(w[:-1],w[1:])


class Derivatives:
    """Finite transducers for all the second endpoint differences."""
    def __init__(self,dictionaries):
        self.ds = tuple(dictionaries)
        self.L = max((len(t) for D in self.ds for t in D),default=2)
        self.zero = tuple(0 for _ in self.ds)
        self.initial = (((),()),None)
        self.hits = {}
        for i,D in enumerate(self.ds):
            for t in D:
                self.hits.setdefault(t,[]).append(i)

    def extend(self,state,x):
        past,inc = state
        word = past+(x,)
        cur = list(self.zero)
        for l in range(2,len(word)+1):
            for i in self.hits.get(word[-l:],()):
                cur[i] = max(cur[i],l-1-sum(d[i] for d in inc[-(l-1):]))
        return word[1-self.L:],(inc+(tuple(cur),))[1-self.L:]

    def step(self,state,x):
        main,drop = state
        return self.extend(main,x),((),()) if drop is None else self.extend(drop,x)

    def output(self,state):
        (_,inc),drop = state
        if not drop or not drop[1]:
            return self.zero
        return tuple(a-b for a,b in zip(inc[-1],drop[1][-1],strict=True))

    def read(self,w):
        s = self.initial
        for x in w:
            s = self.step(s,x)
        return self.output(s)


def horizon_map(alphabet,initial,step,output):
    """Maximum word length reaching each output. None denotes unbounded."""
    index = {initial:0}
    vertices = [initial]
    pred = [0]
    edges = []
    for state in vertices:
        dest = []
        for x in alphabet:
            t = step(state,x)
            j = index.get(t)
            if j is None:
                j = index[t] = len(vertices)
                vertices.append(t)
                pred.append(0)
            dest.append(j)
            pred[j] += 1
        edges.append(dest)
    last = [0]*len(vertices)
    q = deque(i for i,a in enumerate(pred) if not a)
    while q:
        i = q.popleft()
        for j in edges[i]:
            last[j] = max(last[j],last[i]+1)
            pred[j] -= 1
            if not pred[j]:
                q.append(j)
    heights = {}
    for i,s in enumerate(vertices):
        row = output(s)
        prev = heights.get(row,-1)
        heights[row] = None if pred[i] or prev is None else max(prev,last[i])
    return len(vertices),heights


def output_lengths(alphabet,dictionaries,full_support=False):
    machine = Derivatives(dictionaries)
    if not full_support:
        return horizon_map(alphabet,machine.initial,machine.step,machine.output)
    bit = {x:1<<i for i,x in enumerate(alphabet)}
    def step(s,x):
        return machine.step(s[0],x),s[1]|bit[x]
    def out(s):
        return machine.output(s[0]) if s[1]+1==1<<len(alphabet) else machine.zero
    return horizon_map(alphabet,(machine.initial,0),step,out)


def reduced(vectors):
    """Reduced basis keyed by pivots. No floating point or rank tolerance."""
    pivots = {}
    for row in vectors:
        v = [Q(x) for x in row]
        for i,b in pivots.items():
            if v[i]:
                scale = v[i]
                v = [a-scale*z for a,z in zip(v,b,strict=True)]
        i = next((j for j,a in enumerate(v) if a),None)
        if i is None:
            continue
        v = tuple(t/v[i] for t in v)
        for j,a in list(pivots.items()):
            if a[i]:
                pivots[j] = tuple(u-a[i]*z for u,z in zip(a,v,strict=True))
        pivots[i] = v
    return pivots


def contrast(v,choice):
    return tuple(a-v[0] for a in v) if choice else tuple(v)


def tail(heights,K,choice=False):
    return reduced(contrast(row,choice) for row,h in heights.items()
                   if h is None or (K is not None and h>K))


def project(v,basis):
    return tuple(sum(v[i]*b[j] for i,b in basis.items()) for j in range(len(v)))


def recover(dictionaries,basis,residues,modulus,hist,K,N,choice=False):
    """Recover exact scores from pivot residues and the free short counts.

    N is the horizon in characters. This decoder has no access to the rows.
    Use K>=1. For differences the same error interval is used on both sides.
    """
    L = max((len(t) for D in dictionaries for t in D),default=2)
    error = (L-1)*N
    assert K>=1 and modulus*K>(2 if choice else 1)*error
    short,weighted = [0]*len(dictionaries),[0]*len(dictionaries)
    for w,n in hist.items():
        assert 1<=len(w)<=K
        v = contrast([curvature(w,D) for D in dictionaries],choice)
        for j,a in enumerate(v):
            short[j] += a*n
            weighted[j] += (K-len(w)+1)*a*n
    result = short[:]
    for i,b in basis.items():
        a = residues[i]
        upper = (weighted[i]+error)//K
        exact = upper-(upper-a)%modulus
        assert weighted[i]-(error if choice else 0)<=K*exact<=weighted[i]+error
        for j,x in enumerate(b):
            result[j] += (exact-short[i])*x
    assert all(int(t)==t for t in result)
    return tuple(int(t) for t in result)


def modulus(K,N,L,choice=False):
    return ((2 if choice else 1)*(L-1)*N)//K+1


def scores(rows,dictionaries,choice=False):
    return contrast([sum(gain(w,D) for w in rows) for D in dictionaries],choice)
