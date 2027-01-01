"""Supplemental finite checks only. No asymptotic inference. Python 3.10+."""
from collections import Counter
from itertools import permutations, product
from math import prod
import json


def partitions(n, labels=(0,)):
    if len(labels)==n:
        yield labels
    else:
        for tag in range(max(labels)+2):
            yield from partitions(n,labels+(tag,))


def mass(counts):
    return prod(k**k for k in counts.values())


def symmetry():
    # Two independent center probes. Condition on both group indicators
    # selecting the center. J and U are independent uniform bit pairs.
    # For every deterministic assignment of the nine sums to codes W,
    # test 2 H(W|J) >= H(W) with integer arithmetic, not floating point.
    sample=[(j,3*(j[0]+u[0])+j[1]+u[1]) for j,u in product(list(product(range(2),repeat=2)),repeat=2)]
    checked=valid=0
    for z in partitions(9):
        totals=Counter(z[v] for j,v in sample)
        pairs=Counter((j,z[v]) for j,v in sample)
        # H(W)=4-log2(mass(totals))/16
        # H(W|J)=2-log2(mass(pairs))/16
        if mass(totals)<mass(pairs)**2:
            raise AssertionError(z)
        checked+=1
        if max(Counter(z).values())<=4:
            # A two-bit reply can distinguish four joint possibilities.
            valid+=1
            if mass(totals)>2**48:
                raise AssertionError('conditional entropy below one bit')
    if checked!=21147:
        raise AssertionError(checked)
    return dict(partitions=checked,within_reveal_bound=valid)


def cube():
    # All total priority orders, a restricted class of selectors.
    v=tuple(range(8))
    faces=[tuple(x for x in v if x&mask==a)
           for mask in v for a in v if (a&mask)==a]
    best=8
    count=0
    for p in permutations(v):
        choices=[set() for _ in v]
        pairs=set()
        for F in faces:
            y=min(F,key=p.__getitem__)
            for x in F:
                choices[x].add(y)
            # Numeric min and max are opposite corners.
            other=y^min(F)^max(F)
            pairs.add((other,y))
        load=max(map(len,choices))
        if len(pairs)!=27 or sum(map(len,choices))!=27 or 8*load<27:
            raise AssertionError(p)
        count+=1
        best=min(best,load)
    return dict(dimension=3,orders=count,faces=len(faces),min_max_load_over_orders=best)


if __name__=='__main__':
    print(json.dumps(dict(symmetry=symmetry(),cube=cube()),indent=2))
