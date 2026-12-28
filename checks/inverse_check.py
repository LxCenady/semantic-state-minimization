"""Test realizability using fresh automata and an exhaustive small-state oracle."""
from collections import Counter
from itertools import product
from random import Random
import json

from filtration import filtration
from inverse import expose,lower,realizes,synthesize,widths
from sideinfo import dimensions,partitions
from sideinfo_check import canonical,strong


def key(drop,s,h):
    return "/".join(map(str,tuple(drop)+(s,h)))


def exhaustive(nmax=3):
    best = {}
    graph_count = Counter()
    def record(drop,s,h,n):
        while drop and not drop[-1]:
            drop = drop[:-1]
        assert n>=lower(2,drop,s,h)
        best.setdefault((drop,s,h),n)
    for n in range(1,nmax+1):
        for row in product(range(n),repeat=2*n):
            delta = [row[2*p:2*p+2] for p in range(n)]
            if not strong(delta):
                continue
            graph_count[n] += 1
            M = canonical(delta)
            h,curve = filtration(M)
            c = [len(set(t)) for t in partitions(M)]
            assert curve==tuple(n-a for a in c)
            levels = [range(a-b+1) for a,b in zip(curve,curve[1:])]
            for drops in product(*levels):
                for a in range(curve[-1]-h+1):
                    for b in range(h+1):
                        record(drops,a,b,n)
    examples = []
    for (drop,s,h),size in sorted(best.items()):
        if not h:
            assert size==len(synthesize(2,drop,s).states)==lower(2,drop,s,h)
        examples.append([drop,s,h,size])
    # The lower bound 3 does not hold with equality when an unbounded
    # discrepancy and the very first drop are both required.
    assert ((1,),0,1) not in best and lower(2,(1,),0,1)==3
    assert realizes(synthesize(2,(1,),0,1).nxt,(1,),0,1)
    return dict(graphs=dict(graph_count),columns=["drops","soft","hard","minimum"],
                achievable=examples,first_mixed_gap=[[1],0,1,4])


def test(b,drop,s,h,stats,certificate=False):
    M = synthesize(b,drop,s,h)
    n = len(M.states)
    assert strong(M.nxt)
    if not h:
        assert lower(b,drop,s,h)==n
    assert lower(b,drop,s,h)<=n<=(h+1)*lower(b,drop,s,0)
    d = widths(b,drop)
    goal = tuple(s+h+sum(drop[i:]) for i in range(len(d)+1))
    v,seq = filtration(M)
    assert v==h and seq==goal
    E = expose(M)
    assert filtration(E)==(h,goal)
    # Run an exposing periodic input for each action.
    for i in range(E.width):
        w = (1,)*(i+1)+(0,)*(E.width-i)
        score = E.run(w)[1]
        assert score[i]>max((x for j,x in enumerate(score) if j!=i),default=score[i]-1)
        stats["winners"] += 1
    if certificate:
        assert realizes(M.nxt,drop,s,h)
        for j,r in enumerate(goal):
            assert dimensions(M,j+1)[:2]==(h,r)
            stats["independent_certificates"] += 1
    stats["constructions"] += 1
    stats["exact_minima"] += int(h==0)
    return [b,drop,s,h,n,seq]


if __name__=="__main__":
    assert __debug__
    stats = Counter()
    rng = Random(50046)
    examples = [test(*x,stats,True) for x in
                [(2,[1],0,1),(2,[0,0,4],0,0),(3,[3,1],2,0),
                 (2,[],1,2),(3,[0,0,1],1,1),(2,[1,1],0,2),
                 (2,[0]*11+[1],0,0)]]
    for b in (2,3,4):
        for j in range(5):
            try:
                widths(b,[0]*j+[(b-1)**2*b**j+1])
                raise AssertionError("missed an impossible request")
            except ValueError:
                stats["impossible"] += 1
        for i in range(35):
            drop = [rng.randrange(1+min(4,(b-1)**2*b**j)) for j in range(rng.randrange(4))]
            test(b,drop,rng.randrange(4),rng.randrange(2) if i%3==0 else 0,stats)
    print(json.dumps(dict(seed=50046,small=exhaustive(),stats=dict(stats),
                          fields=["alphabet","drops","soft","hard","states","ranks"],
                          examples=examples),indent=2))
