"""Independent rank computations and direct streaming checks for row scores."""
from collections import Counter
from itertools import product
from random import Random
import json

from locality import (Derivatives,contrast,curvature,gain,menus,modulus,output_lengths,
                      recover,residual_rows,scores,statistic,tail)
from overlap import audit,matching
from series import sequence,Span


def vocabulary(ds):
    maximal = [i for i,D in enumerate(ds) if not any(set(D)<set(S) for S in ds)]
    return dict(all=(range(len(ds)),False),value=(maximal,False),choice=(maximal,True))


def collapse(d):
    a = list(d)
    while len(a)>1 and a[-1]==a[-2]:
        a.pop()
    return a


def compare(m,k,L,ds,stats,joint):
    inputs = range(m)
    tests = vocabulary(ds)
    x = sequence(inputs,ds,tests)
    y = audit(inputs,ds,tests)
    table = {}
    for key in tests:
        row = collapse(x["ranks"][key])
        assert row==collapse([y["ranks"][key][0]]+y["ranks"][key])
        stats["compared_curves"] += 1
        table[key] = row
    case = dict(m=m,k=k,L=L,actions=len(ds),maximal=len(tests["value"][0]),
                disjoint=x["original"],merged=x["merged"],tail_dims=x["dims"],
                second_dims=y["dims"],ranks=table)
    if joint:
        n,H = output_lengths(inputs,ds)
        case["joint_states"] = n
        for key,(I,choice) in tests.items():
            # Several joint outputs can have the same projection. Preserve all.
            heights = {}
            for vec,h in H.items():
                u = tuple(vec[i] for i in I)
                before = heights.get(u,-1)
                heights[u] = None if h is None or before is None else max(before,h)
            buckets = {}
            for row,h in heights.items():
                buckets.setdefault(h,[]).append(contrast(row,choice))
            span = Span()
            for row in buckets.get(None,[]):
                span.add(row)
            cap = len(x["dims"])
            for K in range(max(cap,max((h for h in buckets if h is not None),default=0)),-1,-1):
                for row in buckets.get(K+1,[]):
                    span.add(row)
                assert len(span.vectors)==table[key][min(K,len(table[key])-1)]
                stats["joint_comparisons"] += 1
    return case


def direct(stats):
    a = (0,1)
    ds = menus(a,3,3)
    M = Derivatives(ds)
    alts = [matching(a,D) for D in ds]
    for n in range(7):
        for w in product(a,repeat=n):
            d = M.read(w)
            if n>=2:
                x,y = residual_rows(w)
                assert statistic(x,n-1)==statistic(y,n-1)
                assert tuple(r-s for r,s in zip(scores(x,ds),scores(y,ds)))==d
                stats["paired_inputs"] += 1
            for i,D in enumerate(ds):
                assert d[i]==curvature(w,D)
                edges,inc = alts[i]
                p,total = 0,0
                for b in reversed(w):
                    total += inc[p][b]
                    p = edges[p][b]
                assert total==gain(w,D)
                stats["direct_word_scores"] += 1


def stream(rng,stats):
    base = menus(range(2),2,3)
    for mode,(idx,choice) in vocabulary(base).items():
        ds = [base[i] for i in idx]
        _,heights = output_lengths(range(2),ds)
        F = Derivatives(ds)
        cache = {}
        for K in [1,2,3,4,5,6,23,600]:
            active = frozenset(h for h in heights.values() if h is None or h>K)
            if active not in cache:
                cache[active] = tail(heights,K,choice)
            basis = cache[active]
            N = 120
            mod = modulus(K,N,3,choice)
            for rep in range(8):
                rows = []
                rest = N
                while rest:
                    size = rng.randrange(min(rest,31))
                    rows.append(tuple(rng.randrange(2) for _ in range(size)))
                    rest -= size+1
                residues = {i:0 for i in basis}
                for w in rows:
                    state = F.initial
                    for t in w:
                        state = F.step(state,t)
                        step = contrast(state[0][1][-1],choice)
                        for i in basis:
                            residues[i] = (residues[i]+step[i])%mod
                result = recover(ds,basis,residues,mod,statistic(rows,K),K,N,choice)
                assert result==scores(rows,ds,choice)
                stats["residue_decodes"] += 1
                stats["modulus_one"] += int(mod==1)
                if mode=="choice":
                    full = scores(rows,base)
                    pick = idx[max(range(len(ds)),key=result.__getitem__)]
                    assert full[pick]==max(full)
                    stats["maximal_choice"] += 1


def split(stats):
    ds = menus(range(2),1,2)
    for t in range(2,83,2):
        x = [(0,)*(t+1),(0,)*(t-1)]*2
        y = [(0,)*t]*4
        z = [(1,1)]*(2*t-1)
        assert statistic(x+z,t)==statistic(y+z,t)
        for w,target in [(x,((1,1),)),(y,((0,0),))]:
            values = scores(w+z,ds)
            assert values.count(max(values))==1 and ds[values.index(max(values))]==target
        stats["unique_winner_flips"] += 1


if __name__=="__main__":
    assert __debug__
    stats = Counter()
    direct(stats)
    split(stats)
    stream(Random(72135),stats)
    tests = [(2,1,3),(2,2,2),(2,3,2),(3,1,2),(3,2,2),(2,2,3),(2,3,3)]
    cases = [compare(m,k,L,menus(range(m),k,L),stats,(m,k,L)!=(2,3,3)) for m,k,L in tests]
    assert cases[-1]["ranks"]==dict(all=[209,209,207,201,197,197,193],
                                  value=[199,199,197,191,187],choice=[199,199,197,191,187])
    print(json.dumps(dict(seed=72135,stats=dict(stats),cases=cases),indent=2))
