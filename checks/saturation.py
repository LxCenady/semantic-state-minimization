"""Recover scores of arbitrary dictionaries from differences of maximal scores.

Letters are 0,...,m-1. All words of the allowed sizes are candidates.
The oracle receives only maximal dictionaries. It returns the difference
of their savings from an agreed reference. It has no other methods.
"""
from functools import lru_cache


def letters(D):
    return {x for word in D for x in word}


def components(D):
    available = set(D)
    while available:
        group = {min(available)}
        available -= group
        while True:
            seen = letters(group)
            new = {v for v in available if seen.intersection(v)}
            if not new:
                break
            group |= new
            available -= new
        yield tuple(sorted(group))


def loops(xs):
    return tuple((x,x) for x in xs)


def reconstruct(m,budget,L,oracle,spelling=False):
    """Return a callable giving the exact savings under any legal vocabulary."""
    k = budget//2 if spelling else budget
    if spelling:
        assert m>=budget>=4 and L==budget
    else:
        assert L>=3 and k>=2 and m>=(k-1)*(L-1)+2
    ref = loops(range(k))
    assert oracle(ref)==0
    offsets = [0]
    for i in range(1,m):
        pad = [x for x in range(m) if x not in (0,i)][:k-1]
        offsets.append(oracle(loops(sorted(pad+[i])))-oracle(loops(sorted(pad+[0]))))
    base = sum(offsets[:k])

    def padded(D):
        slack = budget-(sum(map(len,D)) if spelling else len(D))
        assert slack>=0
        padding = slack//2 if spelling else slack
        present = letters(D)
        added = [x for x in range(m) if x not in present][:padding]
        assert len(added)==padding
        value = oracle(tuple(sorted(D+loops(added)))) + base
        return k-padding,value-sum(offsets[x] for x in added)

    @lru_cache(None)
    def linear(D):
        if spelling or len(D)==k:
            return padded(D)
        a,b = 0,0
        for group in components(D):
            c,z = padded(group)
            a,b = a+c,b+z
        return a,b

    x,y,z = (0,1),(1,2),(0,1,2)
    c,d = 0,0
    for D,n in [((x,y),2),((x,),-2),((y,),-2),((z,),1)]:
        i,v = linear(D)
        c += n*i
        d += n*v
    assert c>0 and d%c==0
    unknown = -d//c

    def read(D):
        assert all(2<=len(t)<=L for t in D) and len(D)==len(set(D))
        assert (sum(map(len,D)) if spelling else len(D))<=budget
        a,b = linear(tuple(sorted(D)))
        return a*unknown+b
    return read
