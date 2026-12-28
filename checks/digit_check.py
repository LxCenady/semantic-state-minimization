"""Verify the exact effect of projecting one and the same write stream."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random
import json

from digits import Recent,groups


def exhaustive(C,stats):
    m,L = C.m,C.L
    table = []
    for n in range(C.count):
        w = C.last(n)
        h = 0
        for v in w+w:
            h = C.step(h,v)
        assert n==h
        table.append(C.true(w+w))
    minimum = min(max(abs(x-y) for x,y in zip(a,b,strict=True))
                  for a,b in combinations(table,2))
    assert minimum>=C.separation>2*C.error
    stats["separated_pairs"] += C.count*(C.count-1)//2
    for n in range(L+3):
        for w in product(C.words,repeat=n):
            h = 0
            for v in w:
                h = C.step(h,v)
            assert all(abs(x-y)<=C.error for x,y in zip(C.read(h),C.true(w),strict=True))
            stats["prefixes"] += 1
    return dict(base=C.base,length=L,alpha=str(C.alpha),symbols=m,states=C.count,
                gap=str(minimum),tolerance=str(C.error))


def same_stream(stats):
    rng = Random(881168)
    ds = [1,2,4,8,16,32,64]
    ops = [rng.randrange(65) for _ in range(144)]
    letters = groups(64,64)
    full = [0]*64
    summaries = {}
    for g in ds:
        W = groups(64,g)
        C = Recent(W,4)
        h = 0
        full = [Q(0)]*64
        for a in ops:
            full = [(v+x)/2 for v,x in zip(full,letters[a],strict=True)]
            read = [sum(full[i::g]) for i in range(g)]
            h = C.step(h,W[a])
            assert all(abs(x-y)<=C.error for x,y in zip(C.read(h),read,strict=True))
            stats["same_stream_outputs"] += g
        summaries[g] = dict(states=C.count,bits=(C.count-1).bit_length())
    return summaries


if __name__=="__main__":
    assert __debug__
    stats = Counter()
    tests = [Recent(groups(3,3),3),Recent(groups(3,1),5),
             Recent(groups(4,2),3,2,Q(2,5)),Recent([(0,),(1,),(2,)],4,3),
             Recent([(0,0),(1,2),(2,1),(2,2)],3,3,Q(2,9))]
    cases = [exhaustive(c,stats) for c in tests]
    rows = same_stream(stats)
    assert rows[1]["bits"]==4 and rows[64]["bits"]==25
    print(json.dumps(dict(seed=881168,stats=dict(stats),cases=cases,groups=rows),indent=2))
