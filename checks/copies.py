"""Exhaustive small checks for spare-copy layouts, no dependencies."""
from collections import Counter
from itertools import combinations, permutations
from functools import lru_cache
import json

def parse(w, d):
    cost = [0] + [99]*len(w)
    for j in range(1, len(w)+1):
        for i in range(j):
            if w[i:j] in d:
                cost[j] = min(cost[j], cost[i]+1)
    return cost[-1]

@lru_cache(None)
def units(rows):
    live = set().union(*rows)
    succ = {a:b for a,b in permutations(live, 2) if all(
        (a not in w and b not in w) or (a in w and b in w and w.index(a)+1 == w.index(b))
        for w in rows)}
    ans = []
    for x in live-set(succ.values()):
        z = [x]
        while z[-1] in succ:
            z.append(succ[z[-1]])
        ans.append(tuple(z))
    return ans

def normalize(d, rows):
    counts = Counter(x for w in d for x in w)
    blocks = units(rows)
    anchor = {min(b, key=counts.get):b for b in blocks}
    atom = {x:i for i,b in enumerate(blocks) for x in b}
    words = {tuple(y for x in w for y in anchor.get(x,())) for w in d}-{()}
    comp = {tuple(atom[x] for x in w if x in anchor) for w in d}-{()}
    copies = Counter(x for t in comp for x in t)
    expanded = Counter(x for t in words for x in t)
    assert len(comp) == len(words) <= len(d)
    for block in blocks:
        assert all(expanded[x] <= min(counts[y] for y in block) for x in block)
    k = sum(map(len, words))-len(counts)
    duplicated = {i for i in copies if copies[i] >= 2}
    nontrivial = [t for t in comp if len(t)>1]
    support = set().union(*nontrivial)
    assert len(duplicated) <= k and sum(copies[i] for i in duplicated) <= 2*k
    assert len(nontrivial) <= 2*k and len(support) <= 5*k and len(support-duplicated) <= 4*k
    assert all(max(copies[i],copies[j])>=2 for w in comp for i,j in zip(w,w[1:]))
    assert sum(len(t) for t in comp if len(t)>1)<=6*k
    for w in rows:
        assert parse(w,words)<=parse(w,d)
        projected = tuple(atom[x] for x in w if x in anchor)
        assert parse(w,words) == parse(projected,comp)
        assert parse(w,words) >= len(projected)-2*len(duplicated.intersection(projected))
        assert parse(w,d)>=parse(w,blocks)-2*(sum(map(len,d))-len(counts))
    assert sum(map(len, words))<=sum(map(len,d))

def macro_check(rows):
    """Independently enumerate macro languages, baseline feasibility and Pareto fronts."""
    alphabet = sorted(set().union(*rows))
    seq = sorted({w[i:j] for w in rows for i in range(len(w)) for j in range(i+1,len(w)+1)})
    # Unused entries are always dominated. Each useful word or macro is a substring.
    dictionaries = []
    for mask in range(1<<len(seq)):
        d = {w for i,w in enumerate(seq) if mask>>i&1}
        reads = tuple(parse(w,d) for w in rows)
        if max(reads) == 99:
            continue
        m = Counter(x for w in d for x in w)
        vec = tuple(m[x] for x in alphabet)+(len(d),)+reads
        dictionaries.append((mask,vec,sum(m.values())))
    vecs = {v for _,v,_ in dictionaries}
    front = {v for v in vecs if not any(u!=v and all(a<=b for a,b in zip(u,v)) for u in vecs)}
    for mask in range(1<<len(seq)):
        macros = {w for i,w in enumerate(seq) if mask>>i&1}
        generated = sum(1<<i for i,w in enumerate(seq) if parse(w,macros)<99)
        baseline = any(cost==len(alphabet) and not d&~generated for d,_,cost in dictionaries)
        partition = any(cost==len(alphabet) and not d&~mask for d,_,cost in dictionaries)
        covers = front <= {v for d,v,_ in dictionaries if not d&~generated}
        assert baseline == partition == covers
    return 1<<len(seq)

def tight_check(k):
    rows = tuple(t for i in range(k) for t in
                 ((5*i,5*i+2,5*i+3),(5*i+1,5*i+2,5*i+4)))
    assert len(units(rows)) == 5*k and len(set(rows)) == 2*k
    assert sum(map(len, rows)) == 6*k
    normalize(set(rows),rows)
    long = tuple(tuple(j if j%2 else j+offset for j in range(2*k+1))
                 for offset in (0,2*k+2))
    assert sum(map(len,long))-len(set().union(*long)) == k
    assert all(parse(w,units(long))-parse(w,set(long)) == 2*k for w in long)
    normalize(set(long),long)

def projection_check():
    seq = [w for n in range(1,4) for w in permutations(range(3),n)]
    count = 0
    for m in range(1,7):
        for words in combinations(seq,m):
            if sum(map(len,words))>6:
                continue
            d = set(words)
            possible = [w for w in seq if parse(w,d)<99]
            for r in range(1,min(len(possible),4)+1):
                for rows in combinations(possible,r):
                    if len(set().union(*rows))==3:
                        normalize(d,rows)
                        count+=1
    return count

def hardness_check():
    n = 4
    edges = list(combinations(range(n),2))
    total = 0
    for g in range(1<<len(edges)):
        graph = [e for j,e in enumerate(edges) if g>>j&1]
        incident = [sum(1<<j for j,e in enumerate(graph) if x in e) for x in range(n)]
        nxt = len(graph)
        for x in range(n):
            padding = n-incident[x].bit_count()
            incident[x] |= ((1<<padding)-1)<<nxt
            nxt += padding
        best = [100]*(nxt+1)
        for mask in range(1<<nxt):
            size = mask.bit_count()
            best[size] = min(best[size],2*size-sum((mask&c)==c for c in incident))
        for r in range(2,n+1):
            q = n*r-r*(r-1)//2
            feasible = min(best[q:],default=100)<=2*q-r
            clique = any(all(e in graph for e in combinations(v,2))
                         for v in combinations(range(n),r))
            assert feasible==clique
            total+=1
    return total

if __name__ == "__main__":
    assert __debug__
    for k in range(1,9):
        tight_check(k)
    print(json.dumps(dict(projection_cases=projection_check(),
                          macro_families={str(s):macro_check(s) for s in [('abc','abd'),('abab',)]},
                          tight_constructions=16,
                          padded_graph_thresholds=hardness_check()),indent=2))
