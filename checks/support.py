"""Exact alphabet polynomials by grouping the endpoint differences by edges."""
from itertools import combinations,permutations
from math import comb

from series import automata,reachable,advance,Span


def edge_set(w):
    return frozenset(zip(w,w[1:]))


def walk_supports(s):
    """Generate only graphs traversable by a single walk, up to first occurrences."""
    root = (frozenset(),0,1)
    todo,seen = [root],{root}
    graphs = set()
    for G,x,n in todo:
        if G:
            graphs.add((n,G))
        for y in range(n+1):
            H = G|{(x,y)}
            state = H,y,max(y+1,n)
            if len(H)<=s and state not in seen:
                todo.append(state)
                seen.add(state)
    return graphs


def representatives(s):
    """Return (active labels, representative, number of labeled copies)."""
    seen = set()
    for n,G in sorted(walk_supports(s),key=lambda t:(t[0],sorted(t[1]))):
        if G in seen:
            continue
        orbit = {frozenset((p[u],p[v]) for u,v in G)
                 for p in permutations(range(n))}
        seen |= orbit
        yield n,G,len(orbit)


def dictionaries(n,G,k,L,spelling=None):
    words = [(i,) for i in range(n)]
    adj = {i:[j for j in range(n) if (i,j) in G] for i in range(n)}
    for w in words:
        if len(w)<L:
            words.extend(w+(j,) for j in adj[w[-1]])
    tokens = sorted(w for w in words if len(w)>1)
    for r in range(1,min(k,len(tokens))+1):
        for D in combinations(tokens,r):
            if spelling and sum(map(len,D))>spelling:
                continue
            if frozenset().union(*(edge_set(t) for t in D))==G:
                yield D


def subset_terms(D):
    for i in range(1,len(D)+1):
        for T in combinations(D,i):
            yield T,(-1)**(len(D)-i)


def graph_ranks(n,G,k,L,spelling=None):
    """Restrict output to the nonempty inclusion-exclusion terms for this G."""
    ds = {}
    terms = []
    for D in dictionaries(n,G,k,L,spelling):
        terms.append(tuple((ds.setdefault(T,len(ds)),z) for T,z in subset_terms(D)))
    if not ds:
        return [0]
    _,edges,terminal,starts = automata(range(n),ds)
    forms = [[(starts[i],z) for i,z in coeff] for coeff in terms]
    W = reachable(edges,terminal)
    values = []
    while True:
        U = advance(W,edges)
        J = Span()
        for v in U.vectors:
            J.add(tuple(sum(v[i]*c for i,c in form) for form in forms))
        values.append(len(J.vectors))
        if len(U.vectors)==len(W.vectors):
            break
        W = U
    while len(values)>1 and values[-1]==values[-2]:
        values.pop()
    return values


def at(row,K):
    return row[-1] if K is None else row[min(K,len(row)-1)]


def coeffs(k,L,spelling=None):
    s = k*(L-1) if spelling is None else spelling-1
    parts = [[] for a in range(s+2)]
    for n,G,times in representatives(s):
        ranks = graph_ranks(n,G,k,L,spelling)
        parts[n].append((times,ranks))
    result = []
    for group in parts:
        length = max((len(v) for _,v in group),default=1)
        result.append([sum(n*at(v,i) for n,v in group) for i in range(length)])
    return result


def evaluate(C,m,K):
    return sum(comb(m,j)*at(row,K) for j,row in enumerate(C))


def leading(k):
    """Coefficient of the eventual falling factorial of order k(L-1)."""
    from fractions import Fraction
    return Fraction(1,k)+2*(k-1)+comb(k,3)
