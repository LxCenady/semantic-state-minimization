"""Independent checks for a single shared linear update and binary blocks."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from random import Random
from moments import (word, scan, product_value, powers_word, powers_accept, parameters,
                     square, square_bounded, square_uniform)


def residuals(H):
    """All binary histories, using the mathematical square language as oracle."""
    answers = {word((i,i,i*i)) for i in range(H+1)}
    trees = defaultdict(set)
    for s in answers:
        for j in range(min(len(s),H)+1):
            trees[s[:j]].add(s[j:])
    earlier = set()
    bounded = checked = accepted = 0
    permanent = set()
    for d in range(H+1):
        depth = H-d
        here = set()
        earlier = {frozenset(z for z in v if len(z)<=depth) for v in earlier}
        for a in product("01",repeat=d):
            s = "".join(a)
            passed = square(s)
            assert passed==(s in answers)
            checked += 1
            accepted += passed
            ext = trees.get(s,())
            here.add(frozenset(z for z in ext if len(z)<=depth))
            # A shortest successful extension belongs to no other distinct
            # nonempty residual. A viable prefix can finish with x<=H here.
            permanent.add(min(ext,key=len,default=None))
        bounded += len(here-earlier)
        earlier.update(here)
    return bounded,len(permanent),checked,accepted


def sparse_residuals(H):
    # Compute every nonempty residual as a set of literal suffix strings.
    # Include the empty residual once the relevant prefixes are in range.
    data = defaultdict(set)
    for x in range(H+1):
        s = word((x,x,x*x))
        if len(s)>H:
            break
        for t in range(len(s)+1):
            data[s[:t]].add(s[t:])
    for d in range(3):
        assert all("".join(t) in data or "".join(t)=="10" for t in product("01",repeat=d))
    ordered = sorted((*data.keys(),"10"),key=lambda x:(len(x),x))
    chosen = []
    for pre in ordered:
        here = data[pre]
        if all(any(len(s)+len(pre)<=H for s in here.symmetric_difference(old))
               for old in chosen):
            chosen.append(here)
    return len(chosen)


def check_binary():
    rows = []
    checked = hits = 0
    for H in range(16):
        m,u,n,z = residuals(H)
        checked += n
        hits += z
        if H>=11:
            assert m==square_bounded(H)
        assert u==square_uniform(H)
        rows.append([H,m,u])
    for H in range(11,151):
        assert sparse_residuals(H)==square_bounded(H)
    for H in (32,64,128,256,512,1024,2048,4096,8192,16384,65536):
        rows.append([H,square_bounded(H),square_uniform(H)])
    return dict(complete_binary_occurrences=checked,accepting_occurrences=hits,
                sparse_horizons=140,columns=["H","bounded","uniform"],counts=rows)


def check_moments():
    n = 0
    for x,y,pre,post in product(range(11),range(11),range(4),range(4)):
        s = word([pre,x,y,x,x,post])
        c,m = scan(s,6)
        assert product_value(c,m,1)==x*y
        n += 1
    return n


def intended(r,p,q,Qmax):
    s = r[2*p-1]
    first = r[1:p]
    if max(first)>s:
        return False
    return r==powers_word(q,Qmax,s,first)


def test_exponents():
    rng = Random(54018)
    pairs = set()
    for a,b,c,d in product(range(1,11),repeat=4):
        x,y=Q(a,b),Q(c,d)
        if 1<=x<=y and y>1:
            pairs.add((x,y))
    for x,y in sorted(pairs):
        p,q,Qmax = parameters(x,y)
        assert p>q and 2<=q<=Qmax<=p and Q(p,Qmax)==x and Q(p,q)==y
    checks = ok = 0
    rows = []
    for p,q,Qmax in [(3,2,2),(4,2,3),(5,2,5),(5,3,4),(7,4,6)]:
        for _ in range(18):
            s = rng.randrange(4)
            v = [rng.randrange(s+1) for _ in range(p-1)]
            r = powers_word(q,Qmax,s,v)
            variants = [r]
            for i in range(len(r)):
                v = r.copy()
                v[i] += 1
                variants.append(v)
            for _ in range(6):
                v = [rng.randrange(4) for _ in r]
                variants.append(v)
            for v in variants:
                result = powers_accept(word(v),p,q,Qmax)
                assert result==intended(v,p,q,Qmax),(p,q,Qmax,v)
                checks += 1
                ok += result
        rows.append(dict(p=p,q=q,t=Qmax,alpha=str(Q(p,Qmax)),beta=str(Q(p,q))))
    return dict(seed=54018,parameter_pairs=len(pairs),programs=rows,
                tested_words=checks,accepted=ok)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(square=check_binary(),identities=check_moments(),
                          gadgets=test_exponents()),indent=2))
