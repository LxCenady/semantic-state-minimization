"""Audit exact decisions, finite corrections and distinguishing continuations."""
from collections import Counter
from itertools import product
from random import Random
import json

from decisions import Tournament,answer
from filtration import filtration
from sideinfo import factors
from sideinfo import Machine,dimensions,hard_family,witness
from sideinfo_check import strong


def probe(T,K,stats):
    M = T.M
    for mode in ("choice","value"):
        plan = T.compile(mode,K,61)
        P = plan[1]
        h,r,j,B = dimensions(P,K)
        stats["plans"] += 1
        for v,tag in B:
            if isinstance(tag,tuple):
                x,y = hard_family(P,K,tag,1)
            else:
                s,a,b = witness(P,K,tag)
                end = P.shortest()[P.run(s)[0]][0]
                x,y = s+a+end,s+b+end
            suffix = T.separate(x,y,mode)
            u,v = x+x+suffix,y+y+suffix
            assert factors(u,K)==factors(v,K)
            assert len(u)==len(v)
            stats[mode+"_separations"] += 1
            stats["max_test_length"] = max(stats["max_test_length"],len(u))


def audit(T,words,K,N,stats):
    M = T.M
    A = T.compile("choice",K,N)
    B = T.compile("value",K,N)
    for w in words:
        assert len(w)<=N
        truth,winners = answer(M.run(w)[1])
        hist = factors(w,K)
        x = T.encode(A,w)
        y = T.encode(B,w)
        assert T.read(A,x,hist)==winners
        assert T.read(B,y,hist)==truth
        stats["decodes"] += 2
        stats["ties"] += len(winners)>1
        stats["no_representative_won"] += winners.isdisjoint(T.E)
        stats["unique_winner_outside_representatives"] += (
            len(winners)==1 and winners.isdisjoint(T.E))
        stats["unique_winner_dominated_on_cycles"] += (
            len(winners)==1 and all(T.menu.weights[next(iter(winners))]!=T.menu.weights[i]
                                    for i in T.E))
        stats["clipped"] += int(None in x[1])


def sample():
    # Two positional scores, their average, a cycle-equivalent copy with a
    # terminal bonus, and a dominated action that wins some short words.
    d = [(1,1),(0,0)]
    rows = []
    for p in range(2):
        values = []
        for a in range(2):
            x,y = 4*(p==0)*a,4*(p==1)*a
            bonus = 1-2*p
            values.append((x,y,(x+y)//2,x+bonus,(x+y)//2-1+8*bonus))
        rows.append(values)
    T = Tournament(Machine(d,rows))
    assert T.E==(0,1)
    assert answer(T.M.run((0,))[1])[1]=={4}
    assert answer(T.M.run((0,)*9)[1])[1]=={3}
    x,y = (0,0,0,0,1,0,0,0),(0,0,0,1,0,0,0,0)
    t = T.separate(x,y,"choice")
    uv = [u+u+t for u in (x,y)]
    assert factors(uv[0],4)==factors(uv[1],4)
    return T,dict(exposed=T.E,streams=[x,y],suffix=t,
                  scores=[T.M.run(w)[1] for w in uv],
                  extra_dimensions={s:filtration(T.target(s)) for s in ("choice","value")})


if __name__=="__main__":
    assert __debug__
    rng = Random(784879)
    stats = Counter()
    T,example = sample()
    for k in range(1,5):
        probe(T,k,stats)
        audit(T,(w for t in range(10) for w in product(range(2),repeat=t)),k,9,stats)
    for n in range(1,4):
        for case in range(18):
            while True:
                d = [[rng.randrange(n) for _ in range(2)] for p in range(n)]
                if strong(d):
                    break
            weights = [[[rng.randrange(-3,4) for i in range(4)] for a in range(2)] for p in range(n)]
            T = Tournament(Machine(d,weights))
            stats["random"] += 1
            stats["mixtures"] += sum(sum(x!=0 for x in mix)>1 for mix,*_ in T.corrections)
            for K in (1,2,5):
                probe(T,K,stats)
                words = [tuple(rng.randrange(2) for _ in range(rng.randrange(44))) for i in range(20)]
                audit(T,words,K,43,stats)
    print(json.dumps(dict(seed=784879,stats=dict(sorted(stats.items())),example=example),indent=2))
