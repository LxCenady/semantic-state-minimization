"""Construct small rational completions of strict powers with nested row domains."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
import json

from products import q


def split_rows(M):
    """Put the row supports in prefix form by permuting the columns."""
    assert M and M[0] and all(len(v)==len(M[0]) for v in M)
    known = [sum(v[i] is not None for v in M) for i in range(len(M[0]))]
    perm = sorted(range(len(known)),key=lambda i:-known[i])
    rows = []
    for w in M:
        a = [w[i] for i in perm]
        t = sum(c is not None for c in a)
        if any(c is None for c in a[:t]):
            raise ValueError("Row domains are not nested")
        rows.append(tuple(map(Q,a[:t])))
    return rows,perm


def decompose(M):
    rows,perm = split_rows(M)
    forms = {}
    coeff = [dict() for _ in M]
    pivots = {}
    for i in sorted(range(len(M)),key=lambda j:-len(rows[j])):
        v = list(rows[i])
        t = len(v)
        for j in sorted(forms):
            if j>=t or not v[j]:
                continue
            a = v[j]
            coeff[i][j] = a
            v = [x-a*y for x,y in zip(v,forms[j][:t],strict=True)]
        if any(v):
            j = next(k for k,x in enumerate(v) if x)
            assert j not in forms
            forms[j] = tuple(x/v[j] for x in v)
            coeff[i][j] = v[j]
            pivots[j] = i
    # One color is a chain of disjoint closed intervals [j,len(v)-1].
    chains = []
    for j,v in sorted(forms.items()):
        for chain in chains:
            if len(forms[chain[-1]])<=j:
                chain.append(j)
                break
        else:
            chains.append([j])
    assert q(M)==len(chains)
    left,right = [],[]
    for i,row in enumerate(rows):
        left.append({c:(index,coeff[i][j]) for c,chain in enumerate(chains)
                     for index,j in enumerate(chain) if j in coeff[i]})
    for orig in range(len(perm)):
        i = perm.index(orig)
        right.append({c:(index,forms[j][i]) for c,chain in enumerate(chains)
                      for index,j in enumerate(chain) if j<=i<len(forms[j]) and forms[j][i]})
    # The selected rows, reduced against earlier ones, force a triangular minor.
    assert len(set(pivots.values()))==len(pivots)
    for j,v in forms.items():
        assert all(x==0 for x in v[:j]) and v[j]==1
    return left,right,tuple(map(len,chains))


def batch(vector):
    """One coordinate per tuple of colors and sum of local interval numbers."""
    out = {}
    for colors in product(*(v.keys() for v in vector)):
        ids = [v[c] for v,c in zip(vector,colors,strict=True)]
        index = sum(i for i,a in ids)
        out[colors,index] = prod(a for i,a in ids)
    return out


def bound(r,s,n):
    return r**n+n*(s-r)*r**(n-1) if r else 0


def check(M,n):
    left,right,colors = decompose(M)
    r,s = len(colors),sum(colors)
    L = {u:batch([left[i] for i in u]) for u in product(range(len(M)),repeat=n)}
    R = {v:batch([right[j] for j in v]) for v in product(range(len(M[0])),repeat=n)}
    actual = set().union(*L.values(),*R.values())
    budget = bound(r,s,n)
    assert len(actual)<=budget
    checked = 0
    for u,x in L.items():
        legal = ([j for j,y in enumerate(M[i]) if y is not None] for i in u)
        for v in product(*legal):
            ans = sum(a*R[v].get(key,0) for key,a in x.items())
            target = prod(M[i][j] for i,j in zip(u,v,strict=True))
            assert ans==target, (M,u,v,ans,target)
            checked += 1
    return checked,r,s,budget


def audit():
    rng = Random(3019)
    count = total = compressed = 0
    for _ in range(135):
        h,w = rng.randrange(1,6),rng.randrange(1,6)
        perm = list(range(w))
        rng.shuffle(perm)
        M = []
        for _ in range(h):
            t = rng.randrange(w+1)
            M.append([rng.choice((0,0,-1,1,Q(1,2),2)) if j<t else None for j in perm])
        for n in (1,2,3):
            checked,r,s,k = check(M,n)
            assert r**n<=k<=s**n
            count += 1
            compressed += int(k<s**n)
            total += checked
    examples = []
    for m,n in ((2,4),(3,4),(4,3),(5,3)):
        T = [[int(i==j) if j<=i else None for j in range(m)] for i in range(m)]
        checked,r,s,k = check(T,n)
        assert r==1 and s==m and k==n*(m-1)+1
        # A monotone path visits every weight, forcing k independent rows.
        p = [0]*n
        path = [tuple(p)]
        for i in range(n):
            for _ in range(m-1):
                p[i] += 1
                path.append(tuple(p))
        assert len(path)==k
        assert all(prod(T[a][b] for a,b in zip(u,v))==int(i==j)
                   for i,u in enumerate(path) for j,v in enumerate(path[:i+1]))
        examples.append(dict(size=m,power=n,separate=s**n,adaptive=r**n,
                             fixed=k,prescriptions=checked))
    try:
        decompose([[1,None],[None,1]])
    except ValueError:
        pass
    else:
        raise AssertionError("An incomparable pair was accepted")
    return dict(seed=3019, samples=count, prescribed_entries=total,
                strict_improvement=compressed, examples=examples)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(audit(),indent=2))
