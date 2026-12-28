"""Independent directed-walk search, factor identities and tail rank checks."""
from collections import Counter
from itertools import combinations,product
from math import comb,perm
from random import Random
import json

from bigrams import counts,dimensions,eligible,features
from locality import gain,menus,curvature,factors
from series import sequence


def direct(m,k):
    all_edges = list(product(range(m),repeat=2))
    S,W,Z = counts(k,m)
    by_size = Counter()
    n = 0
    for i in range(1,k+1):
        for es in combinations(all_edges,i):
            typ = eligible(es)
            v = len(set(z for x in es for z in x))
            n += 1
            by_size[i,v,typ] += 1
    for i in range(1,k+1):
        for a in range(1,len(W)):
            assert by_size[i,a,"cyclic"]==comb(m,a)*Z[a][i]
            assert by_size[i,a,"cyclic"]+by_size[i,a,"path"]==comb(m,a)*W[a][i]
    assert sum(v for (i,a,t),v in by_size.items() if t!="none")==dimensions(m,k)
    return [m,k,n,dimensions(m,k),dimensions(m,k,None)]


def ranks(m,k):
    a = range(m)
    ds = menus(a,k,2)
    tests = {"full":(range(len(ds)),False)}
    if m>=k+1:
        tests["choice"] = ([i for i,D in enumerate(ds) if len(D)==k],True)
    curves = sequence(a,ds,tests)["ranks"]
    for name,curve in curves.items():
        for K,r in enumerate(curve):
            assert r==dimensions(m,k,K,name=="choice")
        assert curve[-1]==dimensions(m,k,None,name=="choice")
    return [m,k,curves]


def check_words(rng):
    count = 0
    for m in (1,2,3,4):
        letters = range(m)
        edges = list(product(letters,repeat=2))
        for _ in range(400):
            K = rng.randrange(8)
            k = rng.randint(1,min(6,m*m))
            w = tuple(rng.choice(letters) for _ in range(rng.randint(2,32)))
            D = tuple(rng.sample(edges,k))
            assert curvature(w,D)==((-1)**len(w) if set(zip(w,w[1:]))<=set(D) else 0)
            short = sum(n*curvature(x,D) for x,n in factors(w,K).items())
            rem = sum(v for S,v in features(w,k,K).items() if S<=set(D))
            assert short+rem==gain(w,D)
            count += 1
    return count


if __name__=="__main__":
    assert __debug__
    sample = []
    for m in (3,4,26,256):
        for K in (0,1,2,3,20):
            expected = m+5*perm(m,2)//2+int(K<=1)*perm(m,2)+int(K<=2)*perm(m,3)
            assert expected==dimensions(m,2,K)
        sample.append([m,2,dimensions(m,2),dimensions(m,2,2),dimensions(m,2,None)])
    print(json.dumps(dict(seed=61107,identity=check_words(Random(61107)),
         brute_columns=["letters","budget","graphs","all","eventual"],
         brute=[direct(*x) for x in [(1,1),(2,4),(3,9),(4,5),(5,4)]],
         ranks=[ranks(*x) for x in [(1,1),(2,2),(2,3),(3,2),(3,3),(4,2)]],
         large_columns=["letters","budget","all","K2","eventual"],
         examples=sample+[[m,k,dimensions(m,k),dimensions(m,k,2),dimensions(m,k,None)]
                          for m,k in ((12,5),(26,8),(256,16))]),indent=2))
