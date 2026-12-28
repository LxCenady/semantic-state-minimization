"""Audit the alphabet polynomials, including the last drop at length fourteen."""
from collections import Counter
from math import factorial
import json

from bigrams import dimensions
from borders import dimension
from locality import menus,curvature
from series import automata,reachable,advance,Span,sequence
from support import (coeffs,evaluate,at,leading,edge_set,dictionaries,subset_terms)


def late():
    G = frozenset([(0,0),(0,1),(1,0)])
    Ds = list(dictionaries(2,G,2,4))
    ds = {}
    terms = [tuple((ds.setdefault(T,len(ds)),z) for T,z in subset_terms(D)) for D in Ds]
    _,edges,terminal,starts = automata(range(2),ds)
    W = reachable(edges,terminal)
    for _ in range(15):
        W = advance(W,edges)
    J = Span()
    for v in W.vectors:
        J.add(tuple(sum(v[starts[i]]*c for i,c in a) for a in terms))
    n = len(J.vectors)
    assert n==55
    words = ["00010000100001","10000100001000"]
    for word in words:
        w = tuple(map(int,word))
        assert len(w)==14 and edge_set(w)==G
        raw = [curvature(w,D) for D in ds]
        assert J.add(tuple(sum(raw[i]*c for i,c in a) for a in terms))
    return dict(edges=sorted(G),rank_after_14=n,rank_after_13=len(J.vectors),added=words)


def check(k,L,B,stats):
    s = B-1 if B else k*(L-1)
    C = coeffs(k,L,B)
    for row in C:
        assert all(a>=b>=0 for a,b in zip(row,row[1:]))
    assert C[s+1]==[factorial(s+1)]*(s+1)+[0]
    assert C[s][-1]==factorial(s)*(1 if B else leading(k))
    assert at(C[s],s+1)==C[s][-1]
    stats["leading_pairs"] += 1
    if k==1 or L==2:
        for m in [1,2,4,8,21,10**5]:
            for K in [*range(s+4),None,10**30]:
                expected = dimension(m,L,K) if k==1 else dimensions(m,k,K)
                assert evaluate(C,m,K)==expected
                stats["formula_equalities"] += 1
        return
    if (k,L,B)!=(2,4,None):
        for m in ([1,2] if (k,L,B)!=(2,3,None) else [1,2,3]):
            ds = menus(range(m),k,L,B)
            independent = sequence(range(m),ds)["ranks"]["full"]
            for K in range(max(len(independent),max(map(len,C)))+2):
                assert evaluate(C,m,K)==at(independent,K)
                stats["whole_menu_checks"] += 1
    return dict(k=k,L=L,B=B,rows=C,binary=[evaluate(C,2,K)
                      for K in range(max(map(len,C)))],
                large_alphabet_tail=evaluate(C,10**6,None))


if __name__=="__main__":
    assert __debug__
    stats = Counter()
    for k in range(1,6):
        check(k,2,None,stats)
    for L in range(3,7):
        check(1,L,None,stats)
    tables = [check(*pars,stats) for pars in [(2,3,None),(2,4,None),(3,3,None),
                                              (2,4,4),(2,5,5),(3,6,6)]]
    assert tables[2]["binary"][:7]==[209,209,207,201,197,197,193]
    print(json.dumps(dict(stats=dict(stats),late=late(),tables=tables),indent=2))
