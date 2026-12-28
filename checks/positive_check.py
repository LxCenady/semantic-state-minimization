"""Independent checks of the positive sparse reduction, in both directions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random
import json

from arithmetic import Circuit,cycle_pairs
from positive import (INNER,OUTER,check,complete_pair,copies,erase,inspect,inv,
                      mv,project,translate,transpose,wrap)
from ranks import dot


def tiny():
    # Enumerate direction triples in the guarded gates, including their zeros.
    # Compare the alternating-product condition directly to the intended relation.
    values = tuple(map(Q,range(-4,5)))+(Q(1,2),Q(-2,3))
    hits = Counter()
    def feasible(a,b,c,w):
        X = ((a,1),(1,0),(b,1))
        Y = ((1,-c),(1,0),w)
        edges = [dot(X[i],Y[j]) for i,j in cycle_pairs(range(3),range(3))]
        u,v,s,t,p,q = edges
        return bool(all(edges) and u*s*p==v*t*q)
    for x,y,z in product(values,repeat=3):
        plus = feasible(x,y,z,(0,1))
        times = feasible(1-x,1-y,1-z,(1,-1))
        assert plus==(x==y+z and y!=0)
        assert times==(x==y*z and y not in (0,1) and z!=0)
        hits["add"] += int(plus)
        hits["mul"] += int(times)
    return dict(triples=len(values)**3,accepted=dict(hits))


def change(solution,T):
    S = inv(T)
    R,C = solution
    return ({i:mv(transpose(T),x) for i,x in R.items()},
            {j:mv(S,y) for j,y in C.items()})


def gates():
    stats = Counter()
    for a,b in product([Q(0),Q(1),Q(-1),Q(-2),Q(-3),Q(3,2),Q(3),Q(-1,2)],repeat=2):
        c = Circuit(True)
        x,y,z,w = map(c.wire,[a,b,a+b,a*b])
        c.add(z,x,y)
        c.mul(w,x,y)
        c.mul(w,y,x)
        S = c.solution()
        assert c.read(change(S,((1,2),(3,1))))==c.val
        stats["assignments"] += 1
        stats["cycles"] += c.cycles
        if a==b:
            c.add(x,x,0)
            c.mul(w,x,x)
            check(c.entries,c.solution())
            stats["repeated_label"] += 1
    return dict(stats)


def endpoints():
    stats = []
    pts = [v for v in product(range(-4,5),repeat=2) if any(v)]
    for B,r,c in [OUTER,INNER]:
        wanted = dot(r,mv(inv(B),c))
        passed = 0
        for x in pts:
            for v in pts:
                if wanted:
                    if not dot(x,v):
                        continue
                    y = tuple(wanted*a/dot(x,v) for a in v)
                else:
                    if dot(x,v):
                        continue
                    y = v
                U,V = complete_pair(B,r,c,x,y)
                assert dot(x,y)==wanted
                assert tuple(dot(x,v) for v in V)==r
                assert tuple(dot(u,y) for u in U)==c
                passed += 1
        stats.append([str(wanted),passed])
    assert stats[0][0]=="0" and stats[1][0]=="2/3"
    return stats


def loops():
    result = []
    for m in (1,2,3,5,11):
        A,R,C,ports = wrap(m)
        info = inspect(A)
        assert info["degree"]==[4,4] and check(A,(R,C))
        assert {R[i] for i in ports}=={(1,0)}
        w = 4*m
        def walk(start,step,length):
            x,y = start
            edges = Counter()
            gains = []
            for _ in range(length):
                i = x*w+y
                x,y = (x+step[0])%4,(y+step[1])%w
                j = x*w+y
                gains.append(Q(A[j,i],A[i,i]))
                edges[R[i],C[i]] -= 1
                edges[R[j],C[i]] += 1
            assert (x,y)==start
            return edges,gains
        h,_ = walk((0,0),(1,0),4)
        assert sum(abs(v) for v in h.values())==4
        for start in [(a,0) for a in range(4)]:
            v,_ = walk(start,(0,1),w)
            z,values = walk(start,(1,1),w)
            assert all(v[k]==m*h[k] and z[k]==2*m*h[k] for k in set(h)|set(v)|set(z))
            assert all(values[t]*values[t-1]==2 for t in range(w))
        result.append([m,len(ports),len(A),4,w,2*w])
    return result


def heights():
    # Independently enumerate all monotone unit height changes on the
    # horizontal rows of the 4-by-4 torus, anchored at height zero.
    # Each row goes up twice in a period. Requiring each unit square
    # to span at most one unit checks the periodic boundaries as well.
    def rows(first):
        for steps in combinations(range(4),2):
            yield tuple(first+sum(t<i for t in steps) for i in range(4))
    def at(h,i,j):
        return h[i%4][j%4]+2*(i//4+j//4)
    count = attempted = 0
    for vertical in rows(0):
        for H in product(*(rows(t) for t in vertical)):
            attempted += 1
            if any(max(vals)-min(vals)>1 for i,j in product(range(4),repeat=2)
                   if (vals:=[at(H,i+a,j+b) for a,b in product((0,1),repeat=2)])):
                continue
            assert [at(H,i,i) for i in range(5)]==list(range(5))
            count += 1
    assert count
    return dict(attempted=attempted,legal=count)


def small_examples(rng):
    cases = cells = 0
    for n in range(2,6):
        for _ in range(6):
            R,C = [{i:rng.choice([(1,0),(0,1),(1,1)]) for i in range(n)} for side in (0,1)]
            # Keep each endpoint incident to a one by adding two axes.
            R[n] = C[n] = (1,0)
            R[n+1] = C[n+1] = (0,1)
            A = {(i,j):dot(x,y) for i,x in R.items() for j,y in C.items() if dot(x,y)<=1}
            B,S = erase(A,change((R,C),((2,1),(-1,2))))
            T,ports,W = copies(B,S)
            T3,ports3,_ = copies(B)
            assert T==T3 and ports==ports3
            inspect(T)
            Z = project(B,ports,change(W,((1,-1),(3,2))))
            check(A,Z)
            cells += len(T)
            cases += 1
    inactive = {(1,1):1,(0,1):0,(0,0):0}
    for A in [inactive,{}, {(0,0):0}]:
        T,_,_ = translate(A,({0:(0,0),1:(1,0)},{0:(0,0),1:(1,0)}))
        inspect(T)
    return dict(cases=cases,cells=cells,inactive=3)


def end_to_end():
    # x^2=1 at x=-1. A symbolic pass has no access to the solution.
    c = Circuit(True)
    x = c.wire(-1)
    c.mul(1,x,x)
    symbolic = Circuit()
    y = symbolic.wire()
    symbolic.mul(1,y,y)
    assert symbolic.entries==c.entries
    A = c.entries
    B,S = erase(A,c.solution())
    T,ports,W = copies(B,S)
    stats = inspect(T)
    Z = project(B,ports,change(W,((1,3),(2,1))))
    # Decoding uses the surviving original rows and columns. In
    # particular every erased zero is checked from their factors.
    assert c.read(Z)==c.val
    T3,ports3,X = copies(B)
    assert T==T3 and ports==ports3 and check(T3,X,3)
    return dict(binary_entries=len(A),positive_entries=len(B),
                sparse_output=stats,decoded_x=int(c.read(Z)[x]),
                scalar_labels=len(c.val),six_cycles=c.cycles)


def impossible():
    # A numerical separation with an immediate unsatisfiable source.
    # I_3 forces three dimensions over every field.
    A = {(i,j):int(i==j) for i,j in product(range(3),repeat=2)}
    T,ports,W = translate(A)
    assert check(T,W,3)
    return inspect(T)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(seed=759,tiny=tiny(),gates=gates(),endpoints=endpoints(),
                          loops=loops(),heights=heights(),small=small_examples(Random(759)),
                          square=end_to_end(),identity_three=impossible()),indent=2))
