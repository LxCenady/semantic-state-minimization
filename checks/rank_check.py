"""Audit the state compiler against an independent full-input oracle."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product, permutations
import json
import random

from ranks import Menu, basis, bits


MODES = ("profile","value","choice")
ALL_MODES = (*MODES,"winners")


def raw(table,word):
    # Deliberately read the raw table and each event, without the menu's masks.
    valid = {}
    for j,row in enumerate(table):
        if all(row[i] is not None for i in word):
            valid[j] = sum(row[i] for i in word)
    best = max(valid.values(),default=None)
    winners = frozenset(j for j,z in valid.items() if z==best)
    return valid,best,winners


def unrolled_rank(table,mode):
    """Brute force all partially specified minors with determinant by permutations."""
    n = table.n
    M = table.matrix(mode)
    for k in range(min(len(M),n),0,-1):
        for columns in combinations(range(n),k):
            dom = sum(1<<i for i in columns)
            rows = [v for S,v in M if S&dom==dom]
            for minor in combinations(rows,k):
                det = 0
                for pi in permutations(range(k)):
                    prod = (-1)**sum(pi[i]>pi[j] for i,j in combinations(range(k),2))
                    for i,p in enumerate(pi):
                        prod *= minor[i][columns[p]]
                    det += prod
                if det:
                    return k
    return 0


def audit(A,depth,check_minors,log):
    m = Menu(A)
    machines = {mode:m.compile(mode) for mode in ALL_MODES}
    log["menus"] += 1
    for mode in MODES:
        r = m.degree(mode)
        if check_minors:
            assert r==unrolled_rank(m,mode)
            log["minor_tests"] += 1
        for C in range(m.all+1):
            assert m.space(C,mode) == m.exhaustive_space(C,mode)
            assert len(m.space(C,mode))<=r
            log["space_comparisons"] += 1
    for size in range(depth+1):
        for w in product(range(m.n),repeat=size):
            valid,best,winners = raw(A,w)
            answers = {k:mc.read(mc.consume(w)) for k,mc in machines.items()}
            assert valid==answers["profile"] and best==answers["value"], (A,w,answers)
            assert answers["winners"]==winners, (A,w,answers)
            assert answers["choice"] in (winners or {None}), (A,w,answers)
            log["streams"] += 1
    # Validate concrete distinguishing suffixes for all single-coordinate
    # perturbations of each closed positive history and every future face.
    for C in m.closed:
        x = tuple(int(C>>i & 1) for i in range(m.n))
        for S in m.closed:
            if C&~S:
                continue
            for i in bits(C):
                y = tuple(v+int(j==i) for j,v in enumerate(x))
                for mode in ("value","choice"):
                    should = any(v[i] for v in m.directions(S,mode))
                    z = m.suffix(x,y,S,mode)
                    assert should == (z is not None)
                    if z is None:
                        continue
                    results = []
                    for p in (x,y):
                        w = [j for j,t in enumerate(p) for _ in range(2*t+z[j])]
                        results.append(raw(A,w))
                    if mode=="value":
                        assert results[0][1]!=results[1][1]
                    else:
                        assert results[0][2].isdisjoint(results[1][2])
                    log[mode+"_suffixes"] += 1
                    log["longest_suffix"] = max(log["longest_suffix"],sum(z))


def graph_table(n,edges):
    E = set(edges)
    return [[int(i==j) if i==j or i==n or j==n or (min(i,j),max(i,j)) in E else None
             for j in range(n+1)] for i in range(n+1)]


def graph_audit(nmax):
    results = []
    for n in range(1,nmax+1):
        pairs = list(combinations(range(n),2))
        counts = Counter()
        for mask in range(1<<len(pairs)):
            E = {pairs[i] for i in bits(mask)}
            w = max(len(C) for c in range(1,n+1) for C in combinations(range(n),c)
                    if all(e in E for e in combinations(C,2)))
            m = Menu(graph_table(n,E))
            assert m.degree("choice")==w
            assert m.degree("value")==w+1
            assert m.degree("profile")==w+1
            counts[str(w)] += 1
        results.append(dict(vertices=n,clique_sizes=dict(sorted(counts.items()))))
    return results


def switches(m):
    # All ordinary symbols favor the same temporary action. The first
    # switch event removes it and leaves exactly one counter relevant.
    A = [[0]*m+[1]*m,[2]*m+[None]*m]
    A += [[int(i==j) for j in range(m)]+[0 if i==j else None for j in range(m)]
          for i in range(m)]
    return A


def example(m):
    A = switches(m)
    M = Menu(A)
    current = len(M.directions((1<<m)-1,"choice"))
    local = max(len(basis(M.directions(C,"choice"),2*m)) for C in M.closed)
    peak = M.degree("choice")
    assert (current,local,peak)==(0,1,m)
    machine = M.compile("choice")
    # Each distinct vector of even frequencies is pairwise distinguishable.
    states = set()
    for y in product(range(3),repeat=m):
        w = tuple(i for i,t in enumerate(y) for _ in range(2*t))
        state = machine.consume(w)
        assert state not in states
        states.add(state)
        for i in range(m):
            for b in (1,3):
                z = state
                for _ in range(b):
                    z = machine.step(z,m+i)
                assert machine.read(z)==(i+2 if 2*y[i]>b else 0)
    return dict(counters=m, current=current, peak_local=local, future=peak,
                distinct=len(states))


def check():
    log = Counter()
    for n,m in ((3,2),(2,3)):
        for t in product((None,0,1),repeat=n*m):
            A = [t[i:i+n] for i in range(0,n*m,n)]
            audit(A,3,True,log)
    rng = random.Random(6482)
    for _ in range(85):
        n,m = rng.randint(2,5),rng.randint(2,6)
        A = [[rng.choice((None,None,-2,-1,Q(-1,3),0,0,1,Q(3,2),2))
              for _ in range(n)] for _ in range(m)]
        audit(A,4,n<=3,log)
    # Ties on an interior wall, a boundary, equalities and extinct menus.
    for A in ([[0,2],[2,0],[1,1],[1,1]],
              [[1,0],[1,1],[0,1],[0,0]], [[None,1],[1,None]],
              [[0,0],[0,0],[0,0]], [[None,None],[None,None]]):
        audit(A,6,True,log)
    return dict(seed=6482, exact=dict(sorted(log.items())),
                examples=[example(m) for m in range(1,6)],
                graphs=graph_audit(5))


if __name__=="__main__":
    assert __debug__
    print(json.dumps(check(),indent=2))
