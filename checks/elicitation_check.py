"""The solver sees only count tables and a counterfactual yes/no oracle."""
from functools import lru_cache
from itertools import combinations,product
from random import Random
import json

from elicitation import AppendOnly,extension,from_bits,maximal_oracle,parent
from locality import gain,output_lengths,scores,statistic,tail
from saturation import loops,reconstruct


class World:
    def __init__(self,ds,rows):
        self.ds = ds
        self.N = sum(len(w)+1 for w in rows)
        self.scores = scores(rows,ds)
        self.pos = {D:i for i,D in enumerate(ds)}
        self.queries = 0
        self.size = 0
        self.ties = 0
        self.current = list(self.scores)
        self.appended = 0
        self.online_queries = 0

    @lru_cache(None)
    def column(self,row):
        return tuple(gain(row,D) for D in self.ds)

    def append(self,D,continuation):
        self.online_queries += 1
        for row,n in continuation:
            assert n>=0
            self.appended += (len(row)+1)*n
            for i,v in enumerate(self.column(row)):
                self.current[i] += v*n
        return self.current[self.pos[D]]==max(self.current)

    def ask(self,D,continuation):
        """Rescore all maximal vocabularies, even those the test intends to exclude."""
        self.queries += 1
        assert all(n>=0 for row,n in continuation)
        self.size = max(self.size,sum((len(row)+1)*n for row,n in continuation))
        vals = list(self.scores)
        for row,n in continuation:
            vals = [x+n*y for x,y in zip(vals,self.column(row),strict=True)]
        best = max(vals)
        self.ties += vals.count(best)>1
        return vals[self.pos[D]]==best


def families(m,k,L):
    words = sorted(w for n in range(2,L+1) for w in product(range(m),repeat=n))
    ref = loops(range(k)) if m>=k else tuple(sorted(t for t in words if len(t)==2)[:k])
    return (ref,)+tuple(D for D in combinations(words,k) if D!=ref)


def identify_all(m,k,L,seed):
    ds = families(m,k,L)
    _,h = output_lengths(range(m),ds)
    test = []
    for K in (0,2,3,5,25,500):
        B = list(tail(h,K,True).values())
        queries = []
        ties = []
        bits = []
        for rep in range(4):
            rows = [tuple(seed.randrange(m) for _ in range(seed.randrange(5,24)))
                    for _ in range(4)]
            W = World(ds,rows)
            N = W.N
            recovered = from_bits(ds,B,N,K,statistic(rows,K),W.ask)
            assert recovered==scores(rows,ds,True)
            online = AppendOnly(W.append)
            assert from_bits(ds,B,N,K,statistic(rows,K),online)==recovered
            assert W.online_queries==W.queries and online.length==W.appended
            bits.append(W.appended.bit_length())
            size = 2*N+1 if K==0 else min(2*N+1,1+2*(L-1)*N//K)
            assert W.queries<=len(B)*(size-1).bit_length()
            queries.append(W.queries)
            ties.append(W.ties)
        test.append([K,len(B),sum(queries),sum(ties),max(bits)])
    return dict(m=m,k=k,L=L,vocabularies=len(ds),runs=4,tests=test)


def saturated():
    m,k,L = 4,2,3
    ds = families(m,k,L)
    rows = [(0,1,2,0,1,2),(0,)*11,(1,)*6,(2,2,3,2,2,3),(3,0,1,1,2,1)]
    W = World(ds,rows)
    read = reconstruct(m,k,L,maximal_oracle(ds[0],W.N,W.ask))
    online = AppendOnly(W.append)
    forward = reconstruct(m,k,L,maximal_oracle(ds[0],W.N,online))
    data = []
    for D in [(),((0,0),),((0,1,2),),((2,2,3),),((0,1),(1,2)),((0,1,2),(3,0,1))]:
        ans = read(D)
        assert ans==sum(gain(w,D) for w in rows)
        assert forward(D)==ans
        data.append([D,ans])
    assert W.online_queries==W.queries and online.length==W.appended
    return dict(vocabularies=len(ds),N=W.N,queries=W.queries,max_extension=W.size,
                tied_tests=W.ties,recovered=data,sequential_questions=W.online_queries,
                sequential_phases=online.phases,sequential_length=online.length)


def thresholds():
    ds = families(2,2,3)
    rows = [(0,1,0,0,0,1),(1,1,0,1,1)]
    W = World(ds,rows)
    N = W.N
    for i,D in enumerate(ds[1:],1):
        E,C,t,p = parent(D,ds[0])
        gap = W.scores[i]-W.scores[W.pos[E]]
        for z in range(-N,N+1):
            assert W.ask(D,extension(C,t,p,N,z))==(gap>=z)
    return dict(vocabularies=len(ds),queries=W.queries,ties=W.ties)


if __name__=="__main__":
    assert __debug__
    rng = Random(12631)
    data = [identify_all(m,k,L,rng) for m,k,L in [(2,1,3),(2,2,2),(3,2,2),(2,2,3)]]
    print(json.dumps(dict(seed=12631,columns=["K","rank","questions_per_method","ties","max_length_bits"],
                          rank_optimal=data,thresholds=thresholds(),saturated=saturated()),indent=2))
