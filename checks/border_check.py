"""Check the border formula three ways on small alphabets."""
from itertools import product
from random import Random
import json

from borders import period,dimension,unbordered_counts,witness_rank
from locality import curvature,menus
from series import sequence


def tests(m,L):
    a = range(m)
    ds = menus(a,1,L)[1:]
    tokens = [v for v, in ds]
    u = unbordered_counts(m,L)
    assert u[2:]==[sum(len(v)==i and period(v)==i for v in tokens) for i in range(2,L+1)]
    ranks = sequence(a,ds,{"full":(range(len(ds)),False),"choice":(range(len(ds)),True)})["ranks"]
    for key,row in ranks.items():
        for k,v in enumerate(row):
            assert v==dimension(m,L,k,key=="choice")
        assert row[-1]==dimension(m,L,None,key=="choice")
    probes = []
    for K in (0,L,2*L+7):
        rank,n,maxlen = witness_rank(tokens,K)
        assert rank==dimension(m,L,K) and maxlen<=max(K+1,L)+3*L**2
        probes.append([K,rank,n,maxlen])
    return dict(alphabet=m,L=L,words=len(ds),unbordered=u[2:],ranks=ranks,tests=probes)


def periodic():
    r = Random(11358)
    for _ in range(2600):
        w = tuple(r.randrange(2) for _ in range(r.randrange(2,22)))
        p = period(w)
        if p==len(w):
            w += w
            p = period(w)
        d = (len(w)+p-1)//p
        c = r.randrange(d,d+35)
        v = (w[:p]*c)[:len(w)+p*(c-d)]
        expect = (len(w)-1)*(int(c%d==0)-int(c%d==1))
        assert curvature(v,(w,))==expect
    return 2600


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(seed=11358,periodic=periodic(),columns=["K","rank","probes","max_length"],
                          tests=[tests(m,L) for m,L in ((1,10),(2,5),(3,3),(4,3))],
                          larger_cases=[[m,L,dimension(m,L),dimension(m,L,None)]
                                        for m,L in ((2,16),(26,6),(256,8))]),indent=2))
