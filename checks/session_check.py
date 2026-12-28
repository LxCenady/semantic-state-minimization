"""Verify the increasingly long test rows against every competing word."""
from itertools import product
from collections import deque
import json

from sessions import appends,gains,history,markers,mass,trigrams
from locality import gain,statistic


def relaxed(r,target):
    """Unit-cost search allowing arbitrary increments of the r triple counts.

    An exposure is recorded as soon as the necessary anchor inequality holds.
    This relaxation ignores any competing word other than the common pair.
    """
    root = tuple((False,0) for i in range(r))
    seen = {root}
    todo = deque([root])
    # A known feasible cost is used only for pruning. Each future tested
    # coordinate must cover its current deficit, even ignoring all growth
    # on the other coordinates as it is increased.
    cap = sum(len(w)//3 for group in appends(r,target,1) for _,w in group)
    while todo:
        v = todo.popleft()
        used = sum(t for _,t in v)
        num = sum(a for a,_ in v)
        if num==target:
            return used,len(seen)
        need = sorted(max(0,r+used-2*t-2) for covered,t in v if not covered)
        if used+sum(need[:target-num])>cap:
            continue
        for i,(covered,n) in enumerate(v):
            if covered:
                # Incrementing a covered coordinate cannot lower any future threshold.
                continue
            child = tuple(sorted(v[:i]+((2*n+4>=r+used+1,n+1),)+v[i+1:]))
            if child not in seen:
                seen.add(child)
                todo.append(child)
    raise AssertionError("full exposure missing")


def split_costs(r,one):
    # Independent minimization over every partition of the r coordinates.
    prev = one
    out = [prev[-1]]
    for s in range(2,r+1):
        prev = [min(prev[k-i]+one[i] for i in range(k+1)) for k in range(r+1)]
        assert all(u==mass(r,k,s) for k,u in enumerate(prev))
        out.append(prev[-1])
    return out


def tests(r):
    words = trigrams(r)
    count = 0
    hist = statistic(history(words,0),2)
    base = gains(history(words,0))
    for mask in range(2**r):
        rows = history(words,mask)
        assert statistic(rows,2)==hist
        expected = dict(base)
        for i,t in enumerate(words):
            if mask>>i&1:
                expected[t] = 2
        assert gains(rows)==expected
        for s in range(1,r+1):
            found = 0
            used = 0
            for group in appends(r,r,s):
                x = ()
                for i,delta in group:
                    x += delta
                    used += len(delta)
                    data = gains(rows+(x,))
                    if r==3:
                        for k in (2,3):
                            for u in product(range(r+2),repeat=k):
                                assert data.get(u,0)==sum(gain(row,(u,)) for row in rows+(x,))
                    if data[words[i]]==max(data.values()):
                        found |= 1<<i
                    count += 1
            assert found==mask and used==3*mass(r,r,s)
    return dict(r=r,histories=2**r,questions=count,cost_by_session_count=[
                3*mass(r,r,s) for s in range(1,r+1)])


def binary(L):
    words = markers(L)
    assert len(words)==len(set(words))
    prefixes = {w[:i] for w in words for i in range(1,L)}
    assert not any(w[i:] in prefixes for w in words for i in range(1,L))
    # Sample every candidate on the four rows giving its coordinate.
    for w in words[:32]:
        assert statistic((w,w[1:-1]),L-1)==statistic((w[:-1],w[1:]),L-1)
        p,q = gains((w,w[1:-1]),L),gains((w[:-1],w[1:]),L)
        assert p.pop(w)==L-1 and p==q
    return [L,len(words),min((gains((w,),2)[0,1] for w in words),default=0)]


if __name__=="__main__":
    assert __debug__
    low = []
    for r in range(3,6):
        data,visits = zip(*(relaxed(r,target) for target in range(r+1)))
        data,states = list(data),sum(visits)
        assert data==[mass(r,k,1) for k in range(r+1)]
        low.append(dict(r=r,visited=states,one=data,split=split_costs(r,data)))
    print(json.dumps(dict(relaxation=low,full_menu=[tests(r) for r in range(3,8)],
                          binary_columns=["word_length","family_size","least_01_count"],
                          binary=[binary(n) for n in (8,10,12,14,16)]),indent=2))
