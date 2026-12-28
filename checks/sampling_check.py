"""Direct probes for conditional versus readout-only sufficient state."""
from itertools import combinations,product
from random import Random
from collections import Counter
import json

from sampling import costs,direct,Online,Terminal,factors,family


def simulate(rng):
    stats = Counter()
    for p in range(1,7):
        for mask in range(1,1<<p):
            R = tuple(r for r in range(p) if mask>>r&1)
            for K in range(1,p+2):
                b = rng.choice((2,3,4))
                base,x,y,d = costs(b,p,R,K)
                assert x<=y<=base
                P,T = Online(p,R,K),Terminal(p,R,K,d)
                a,c = P.start,T.start
                w,H = (),Counter()
                for _ in range(3*p+5):
                    assert direct(w,p,R)==P.read(a,H)==T.read(c,H)
                    v = rng.randrange(b)
                    a,c = P.step(a,H,v),T.step(c,v)
                    w += (v,)
                    for i in range(1,min(len(w),K)+1):
                        H[w[-i:]] += 1
                    stats["comparisons"] += 1
                stats["models"] += 1
    return dict(stats)


def check_words():
    pairs = 0
    for b,p in [(2,n) for n in range(1,6)]+[(3,3)]:
        for K in range(1,p+1):
            for (u,x),(v,y) in combinations(family(b,p,K),2):
                i = max(i for i in range(p) if u[i]!=v[i])
                delay = max(0,K-1-(p-1-i))
                suffix = (0,)*delay
                assert factors(x+suffix,K)==factors(y+suffix,K)
                assert direct(x+suffix,p,[i+1])!=direct(y+suffix,p,[i+1])
                pairs += 1
    return pairs


def exhaust(p,R,K,horizon,max_n):
    # A candidate update table can use any decoder on (private state,H).
    rows = [(w,frozenset(factors(w,K).items()),direct(w,p,R))
            for n in range(horizon+1) for w in product(range(2),repeat=n)]
    totals = {}
    for n in range(1,max_n+1):
        fail = Counter()
        for delta in product(range(n),repeat=2*n):
            data = {}
            for w,H,t in rows:
                u = 0
                for x in w:
                    u = delta[u*2+x]
                if data.setdefault((u,H),t)!=t:
                    fail[len(w)] += 1
                    break
        assert sum(fail.values())==n**(2*n)
        totals[n] = dict(sorted(fail.items()))
    return dict(p=p,R=R,K=K,failed_by_first_length=totals)


if __name__=="__main__":
    assert __debug__
    test = [(2,2,[0],1),(2,2,[0],2),(2,2,[0,1],2)]
    rows = [exhaust(p,R,K,9,3) for b,p,R,K in test]
    examples = test+[(2,8,[0,2,4,6],3),(2,8,list(range(7)),6),(2,100,[0],100),
                     (2,100,list(range(100)),100),(2,100,list(range(100)),101)]
    print(json.dumps(dict(seed=44785,simulation=simulate(Random(44785)),pairs=check_words(),
          exact_search=rows,columns=["b","p","mask","K","none","online","end","divisor"],
          costs=[[b,p,sum(1<<i for i in R),K,*costs(b,p,R,K)] for b,p,R,K in examples]),indent=2))
