"""Exhaustive automata, separated reachable witnesses and sparse-code checks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random
import json

from gated import AddressCode,choose_index,unchoose


def reachable(d,b,r,m):
    """Independent breadth-first search over integer vectors with one-step writes."""
    ans = [(0,)*d]
    seen = set(ans)
    moves = [(keys,values) for k in range(1,r+1)
             for keys in combinations(range(d),k) for values in product(range(m),repeat=k)]
    for v in ans:
        y = tuple(x//b for x in v)
        for keys,vals in moves:
            a = list(y)
            for i,u in zip(keys,vals,strict=True):
                a[i] = u
            a = tuple(a)
            if a not in seen:
                ans.append(a)
                seen.add(a)
    return seen,len(seen)*len(moves)


def trace(C,index,stats):
    packed = 0
    truth = {}
    for writes in C.realizing_inputs(index):
        before = truth
        truth = {i:x/C.b for i,x in before.items()}
        truth.update({i:C.beta*x+C.gamma*before.get(i,0) for i,x in writes.items()})
        packed = C.update(packed,writes)
    assert packed==index
    digits = C.unpack(index)
    assert C.pack(digits)==index
    assert {i:x*(C.levels-1)/C.beta for i,x in truth.items()}==digits
    stats["reachable_packing_witnesses"] += 1


def small(d,b,r,eps,stats):
    C = AddressCode(d,b,eps,r)
    m = C.levels
    bfs,steps = reachable(d,b,r,m)
    stats["bfs_transitions"] += steps
    box = set()
    for y in product(range(m),repeat=d):
        if all(x*b**(j//r)<=m-1 for j,x in enumerate(sorted(y,reverse=True))):
            box.add(y)
    assert len(bfs)==C.size and box==bfs
    indices = {C.pack({i:x for i,x in enumerate(v) if x}) for v in bfs}
    assert indices==set(range(C.size))
    for i in indices:
        trace(C,i,stats)
    return [d,b,r,str(eps),m,C.size,C.bits]


def large(d,b,r,eps,rng,stats):
    C = AddressCode(d,b,eps,r)
    for i in [0,1,C.size-2,C.size-1]+[rng.randrange(C.size) for _ in range(38)]:
        trace(C,i,stats)
    truth = {}
    index = 0
    for t in range(240):
        writes = {j:rng.choice((Q(0),Q(1),Q(rng.randrange(997),996)))
                  for j in rng.sample(range(d),rng.randint(1,r))}
        truth = {i:x/b for i,x in truth.items()}
        truth.update(writes)
        index = C.update(index,writes)
        assert C.unpack(index)=={i:C.quantize(x) for i,x in truth.items() if x>2*eps}
        for i in list(writes)+[rng.randrange(d)]:
            assert abs(C.read(index,i)-truth.get(i,0))<=eps
            stats["address_reads"] += 1
    return [d,b,r,str(eps),C.levels,C.size,C.bits]


def partial(stats):
    # For each code digit examine the two extreme incoming values in its cell.
    # Each target cell must contain the whole transported source interval.
    for b,e,eta in product([2,3,5],[Q(1,32),Q(1,7),Q(2,17)],
                           [Q(1,3),Q(19,20),Q(127,128),Q(1)]):
        C = AddressCode(4,b,e,beta=eta)
        if eta>(C.levels-1)*2*e:
            for n in [0,1,C.size//2,C.size-1]:
                trace(C,n,stats)
        for k in range(C.levels):
            a,B = k*C.step,k*C.step+2*e
            assert (k//b)*C.step<=a/b<=B/b<=(k//b)*C.step+2*e
            for j in range(101):
                v = Q(j,100)
                h = C.quantize(v,k)
                assert 0<=h<C.levels
                assert h*C.step<=C.beta*v+C.gamma*a<=C.beta*v+C.gamma*B<=h*C.step+2*e
                stats["partial_write_enclosures"] += 1


def boundaries(stats):
    for b,e in product([2,3,5,7],[Q(1,32),Q(3,25),Q(1,7),Q(1,2)]):
        C = AddressCode(3,b,e)
        for i in range(C.levels+1):
            for u in [Q(-1,100000),0,Q(1,100000)]:
                x = min(1,max(0,2*e*i+u))
                assert C.quantize(Q(x)/b)==C.quantize(x)//b
                stats["ties_and_neighbours"] += 1


if __name__=="__main__":
    assert __debug__
    stats = Counter()
    for n in range(12):
        for h in range(n+1):
            for x in combinations(range(n),h):
                assert unchoose(n,h,choose_index(x))==list(x)
                stats["subset_indices"] += 1
    boundaries(stats)
    partial(stats)
    cases = [(2,2,1,Q(1,32)),(3,2,1,Q(1,32)),(4,2,1,Q(1,16)),
             (5,2,2,Q(1,8)),(3,3,2,Q(2,27)),(3,4,1,Q(1,17)),
             (4,3,1,Q(1,10)),(2,2,2,Q(1,7)),(4,2,1,Q(3,5))]
    samples = [small(*row,stats) for row in cases]
    rng = Random(65621)
    test = [(64,2,1,Q(1,32)),(64,2,2,Q(1,32)),(128,2,1,Q(1,512)),
            (10**9,3,1,Q(1,1000)),(10**12,2,2,Q(1,129))]
    sparse = [large(*row,rng,stats) for row in test]
    assert sparse[0][-2:]==[2190612433,32]
    print(json.dumps(dict(seed=65621,stats=dict(stats),
          columns=["keys","radix","writes","error","levels","states","bits"],
          exhaustive=samples,sparse=sparse),indent=2))
