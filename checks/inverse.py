"""Synthesize a controller with a prescribed sequence of memory ranks.

Input drop[j-1] counts dimensions lost when increasing K from j to j+1.
soft,hard are dimensions at infinity requiring small and large counters.
"""
from itertools import product

from sideinfo import Machine,paths,partitions
from filtration import filtration


def ceildiv(n,d):
    return (n+d-1)//d


def widths(b,drop):
    if b<2 or any(t<0 for t in drop):
        raise ValueError("Use at least two letters and nonnegative drops.")
    d = [0]*(len(drop)+1)
    for j in reversed(range(len(drop))):
        d[j] = max(ceildiv(drop[j],b-1),ceildiv(d[j+1],b))
    if d[0]>b-1:
        raise ValueError("The requested losses exceed the alphabet capacity.")
    while d and not d[-1]:
        d.pop()
    return d


def lower(b,drop,soft,hard):
    return 1+sum(widths(b,drop))+ceildiv(soft+hard,b-1)


def synthesize(b,drop,soft=0,hard=0):
    assert soft>=0 and hard>=0
    d = widths(b,drop)
    drop = tuple(drop[:len(d)])
    # A prefix tree with no word beginning in zero.
    levels = [[()]]
    for i,count in enumerate(d):
        options = [w+(a,) for w in levels[i] for a in range(int(not i),b)]
        assert len(options)>=count
        levels.append(options[:count])
    words = sum(levels,[])
    index = {w:i for i,w in enumerate(words)}
    c = len(words)
    t = ceildiv(soft,b-1)
    words += [()]*t
    def root(i):
        return i+c-1 if i else 0
    def nxt(p,a):
        if not a and not words[p]:
            j = p-c+1 if p else 0
            return root((j+1)%(t+1))
        v = words[p]+(a,)
        while v not in index:
            v = v[1:]
        return index[v]
    def contrast(x,a):
        return int(x==a)-int(not a)
    positions = [p for p in range(len(words))]
    letters = list(range(1,b))
    slots = []
    for level,used in zip(levels[1:],drop,strict=True):
        slots.extend(list(product(level,letters))[:used])
    extra = list(product(range(c,len(words)),letters))[:soft]
    base = [[tuple(contrast(x,a)*int(words[p][-len(w):]==w) for w,x in slots)
             +tuple(contrast(x,a)*int(p==u) for u,x in extra)
             for a in range(b)] for p in positions]
    # Add the positional coordinates and retain just the reachable states.
    states = [(0,0)]
    ids = {states[0]:0}
    delta,weight = [],[]
    for p,i in states:
        out,values = [],[]
        for a in range(b):
            v = (nxt(p,a),(i+1)%(hard+1))
            if v not in ids:
                ids[v] = len(states)
                states.append(v)
            out.append(ids[v])
            values.append(base[p][a]+tuple(int(a==1 and u==i) for u in range(hard)))
        delta.append(out)
        weight.append(values)
    return Machine(delta,weight)


def expose(M):
    """Add a reference action and free, symbol-count-based bonuses."""
    d = M.width
    scale = 2*max((abs(z) for row in M.weight for v in row for z in v),default=0)+1
    def inc(v,a):
        return tuple((0 if i==0 else v[i-1])+scale*(2*(i+1)*(d+2)*int(a==1)-(i+1)**2)
                     for i in range(d+1))
    return Machine(M.nxt,[[inc(v,a) for a,v in enumerate(row)] for row in M.weight])


def realizes(delta,drop,soft,hard):
    """Test a fixed transition structure without searching over the weights."""
    n,b = len(delta),len(delta[0])
    if not all(len(paths(delta,p))==n for p in range(n)):
        return False
    M = Machine(delta,[[tuple(int(j==b*p+a) for j in range(n*b))
                         for a in range(b)] for p in range(n)])
    c = [len(set(t)) for t in partitions(M)]
    for j,v in enumerate(drop):
        if v and (j+1>=len(c) or v>(b-1)*(c[j+1]-c[j])):
            return False
    if soft+hard>(b-1)*(n-c[-1]):
        return False
    h,r = filtration(M)
    assert r==tuple((n-x)*(b-1) for x in c)
    return hard<=h and soft<=r[-1]-h
