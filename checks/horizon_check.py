"""Cross-check profile synthesis using independent identities and literal words."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, combinations
import json
from math import comb, prod
from random import Random

from horizons import (Program, beta_density, branches, from_density, integral,
                      profile, raw_coefficient, split)


def truncated_powers(s,x):
    # Distinct knots. Integrate the slice formula on each side of a vertex.
    return x**len(s)-sum((max(Q(0),a*x-1)**len(s)/
        (a*prod(a-b for b in s if b!=a)) for a in s),Q(0))


def shapes():
    tested = 0
    ticks = [Q(j,10) for j in range(11)]
    points = (Q(1),Q(5,4),Q(3,2),Q(2),Q(5,2),Q(3))
    for d in range(1,6):
        for s in combinations(points,d):
            terms = {s:Q(1)}
            pure = split(terms)
            assert sum(w/prod(t) for t,w in pure.items())==1/prod(s)
            for x in ticks:
                assert profile(terms,x)==truncated_powers(s,x)
                tested += 1
    returned = 0
    for d in range(2,9):
        for i in range(1,d):
            a,b = Q(3,2),Q(7,3)
            s = (a,)*i+(b,)*(d-i)
            p = beta_density(s)
            assert integral(p,a,b)==1
            assert from_density(d,pieces=[(a,b,p)],finite=True)=={s:1}
            returned += 1
    a,b = Q(2),Q(3)
    # Positive even though the middle Bernstein coefficient is negative.
    p = [Q(626,100),-5,1]
    p = [c/integral(p,a,b) for c in p]
    groups = from_density(4,pieces=[(a,b,p)],finite=True)
    assert len(groups)>1
    for t in (Q(1,5),Q(3,8),Q(7,16),Q(1,2),Q(3,4)):
        y = min(b,max(a,1/t))
        ref = integral(p,a,y)*t**4+integral(p,y,b,4)
        assert profile(groups,t)==ref
    # An isolated rational zero at 5/2 is possible.
    rational = from_density(4,pieces=[(a,b,[75,-60,12])],finite=True)
    assert len(rational)==2
    # This nonnegative degree-four polynomial vanishes at sqrt(5).
    bad = [25,0,-10,0,1]
    bad = [c/integral(bad,a,b) for c in bad]
    for f,reason in [
        (lambda:from_density(6,pieces=[(2,3,bad)]),"irrational"),
        (lambda:from_density(4,pieces=[(2,3,[-75,60,-12])]),"positive"),
        (lambda:from_density(1,atoms=[(1,1)],finite=True),"finite"),
        (lambda:from_density(2,pieces=[(1,2,[1])],finite=True),"finite"),
        (lambda:from_density(3,pieces=[(2,3,[75,-60,12])]),"degree"),
        (lambda:from_density(1,atoms=[(2,Q(1,2))]),"total")]:
        try:
            f()
        except ValueError as err:
            assert reason in str(err),str(err)
        else:
            raise AssertionError("invalid distribution accepted")
    return dict(distinct_knot_values=tested,beta_roundtrips=returned,
                subdivision_terms=len(groups),rational_zero_terms=len(rational),
                invalid_inputs=6)


def selector(j,width):
    return format(j,f"0{width}b") if width else ""


def oracle(m,word):
    """Parse literal runs. No shared update or readout code with the generator."""
    w = m.width
    if len(word)<w:
        return 0
    j = int(word[:w] or "0",2)
    if j>=len(m.slopes):
        return 0
    s = m.slopes[j]
    z,d = s.count(1),len(s)
    chunks = word[w:].split("1")
    if z==d:
        i = (len(chunks)-1)%d
        val = sum(len(t) for t in chunks[i::d])
        return len(m.slopes)*val+j+1
    if len(chunks)!=d+(d-z)+int(len(m.slopes)>1)+1:
        return 0
    tail = len(chunks.pop())
    if tail>=max(1,z):
        return 0
    if len(m.slopes)>1 and len(chunks.pop())!=j:
        return 0
    for i in range(z,d):
        x,r = divmod(len(chunks[i]),s[i].denominator)
        if r or len(chunks.pop())!=(s[i].numerator-s[i].denominator)*x:
            return 0
    return 1+len(chunks[tail]) if z else 1


def accepted(m,j,v,probe):
    s = m.slopes[j]
    fill = [x*t.denominator for x,t in zip(v,s)]
    drain = [x*(t.numerator-t.denominator) for x,t in zip(v,s) if t>1]
    tag = [j] if len(m.slopes)>1 else []
    return selector(j,m.width)+"".join("0"*k+"1" for k in fill+drain[::-1]+tag)+"0"*probe


def programs():
    rng = Random(452544)
    tasks = [
        {(Q(7,4),):1},
        {(2,3):1},
        {(1,1,2):1},
        {(1,1):Q(1,3),(1,2):Q(1,3),(2,3):Q(1,3)},
        from_density(1,atoms=[(2,Q(2,5)),(3,Q(3,5))],finite=True),
        from_density(4,pieces=[(2,3,[75,-60,12])],finite=True),
        {(1,):Q(1,2),(Q(3,2),):Q(1,2)}]
    checks = positives = 0
    records = []
    for terms in tasks:
        m = Program(terms)
        assert m.bounded_lead/m.uniform_lead==profile(terms,1)
        for s,n in branches(terms):
            assert Q(n)*raw_coefficient(s)/m.uniform_lead==terms[s]
        for d in range(11):
            for u in product("01",repeat=d):
                a = "".join(u)
                assert m.evaluate(a)==oracle(m,a)
                checks += 1
        for j,s in enumerate(m.slopes):
            if s[-1]==1:
                continue
            for _ in range(12):
                v = [rng.randrange(5) for _ in s]
                h = rng.randrange(max(1,s.count(1)))
                w = accepted(m,j,v,h)
                assert m.evaluate(w)==oracle(m,w)>0
                positives += 1
                k = rng.randrange(len(w))
                alt = w[:k]+("1" if w[k]=="0" else "0")+w[k+1:]
                assert m.evaluate(alt)==oracle(m,alt)
                checks += 2
        records.append(dict(d=m.d,branches=len(m.slopes),controls=len(m.table),
                            ratio=str(profile(terms,1))))
    return dict(seed=452544,programs=records,word_checks=checks,
                designated_successes=positives)


def residual_counts(machine,H):
    """Literal definition of the bounded optimum, independent of the run count."""
    last = set()
    result = 0
    for n in range(H+1):
        here = set()
        pref = ["".join(w) for w in product("01",repeat=n)]
        suff = ["".join(w) for d in range(H-n+1) for w in product("01",repeat=d)]
        for u in pref:
            here.add(tuple(machine.evaluate(u+v) for v in suff))
        last = {v[:len(suff)] for v in last}
        result += len(here-last)
        last.update(here)
    return result


def uniform_tail(rem,A,D):
    # For each x >= 1 there are D possible suffix demands whose earliest
    # depths, excluding all separators and earlier runs, are Ax ... Ax+D-1.
    if rem<0:
        return 0
    whole = max(0,(rem+1-D)//A)
    last = rem//A
    return 1+whole*D+(last-whole)*(rem+1)-A*(last*(last+1)-whole*(whole+1))//2


def endpoint(s,H,bounded):
    """Exact large-H count for a Boolean single branch, O(dH) integer ops."""
    d = len(s)
    assert min(s)>1
    # The threshold below is sufficient for the dead state to be necessary.
    assert H>=2*d+(d+1)*max(v.numerator for v in s)
    total = 2  # Terminal and dead.
    ways = [1]+[0]*H
    for i,t in enumerate(s):
        A,S = t.denominator,t.numerator
        for u,w in enumerate(ways):
            if not w:
                continue
            if bounded:
                r = H-u-2*d
                if r>=0:
                    total += w*(2+S*(r//S))
            else:
                total += w*(max(0,H-u-i+1)+uniform_tail(H-u-(2*d-i-1),A,S-A))
        step = S if bounded else A
        for u in range(step,H+1):
            ways[u] += ways[u-step]
    return total


def finite_checks():
    data = []
    # For small integer horizons we enumerate only affordable cases.
    for slope in (Q(2),Q(3),Q(3,2)):
        s = (slope,)
        m = Program({s:1})
        for h in range(2+2*slope.numerator,11):
            assert residual_counts(m,h)==endpoint(s,h,True)
            data.append([str(slope),h])
    limits = []
    for t in [(2,3),(Q(7,4),Q(9,5)),(Q(5,3),2,3),(2,3,4,5)]:
        s = tuple(map(Q,t))
        lead = raw_coefficient(s)
        small = []
        for H in (1024,8192,65536):
            a,b = endpoint(s,H,True),endpoint(s,H,False)
            assert abs(Q(a,H**len(s))/(lead/prod(s))-1)<Q(100,H)
            assert abs(Q(b,H**len(s))/lead-1)<Q(100,H)
            small.append([H,a,b])
        limits.append(dict(slopes=list(map(str,s)),ratio=str(1/prod(s)),
                           counts=small))
    return dict(enumerated_endpoints=len(data),limit_examples=limits)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(shapes=shapes(),programs=programs(),finite=finite_checks()),indent=2))
