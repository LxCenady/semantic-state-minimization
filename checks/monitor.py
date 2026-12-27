"""Exact small-instance tests. No corpus, external packages or network."""
import json
from itertools import product
from functools import lru_cache


@lru_cache(None)
def parses(word):
    # All possible sets of whole phrases used in a parse. No repeated tokens.
    if not word:
        return (frozenset(),)
    return tuple(tail | {word[:k]} for k in range(1,len(word)+1)
                 for tail in parses(word[k:]))


def words(g,m,mask):
    # Individual probes force all separators to stay live even after acceptance.
    hot=tuple(range(g))
    group=[tuple(g+j*m+i for j in range(g-1)) for i in range(m)]
    rows=[hot]+[(x,) for col in group for x in col]
    for i,col in enumerate(group):
        if mask>>i&1:
            rows.append(tuple(x for pair in zip(hot,col) for x in pair)+(hot[-1],))
    return rows


def best(g,m,mask):
    rows=words(g,m,mask)
    base=g+(g-1)*m
    ans=[g+1]*(g+1)
    # Any feasible dictionary can be pruned to one parse per word.
    for factors in product(*(parses(s) for s in rows)):
        cost=sum(map(len,frozenset.union(*factors)))
        for k in range(cost-base,g+1):
            ans[k]=min(ans[k],len(factors[0]))
    return ans


def floor(g,k):
    return max(1,min(g,g+1-k))


def active_support(rows):
    # Independent forced-neighbor test, computed from the actual remaining rows.
    return {(x,y) for x,y in zip(rows[0],rows[0][1:])
            if all((x not in s and y not in s) or
                   (x in s and y in s and s.index(y)==s.index(x)+1) for s in rows)}


def quotient(trans,out):
    states=list(trans)
    def canon(keys):
        rank={}
        return {s:rank.setdefault(keys[s],len(rank)) for s in states}
    q=canon(out)
    while True:
        nq=canon({s:(q[s],tuple(q[u] for u in trans[s])) for s in states})
        if q==nq:
            return len(set(q.values()))
        q=nq


def two_dfas(machines):
    # Reachable synchronized pre-commit product of two binary 2-state DFAs.
    delta={}
    seen={(0,0)}
    todo=list(seen)
    while todo:
        p=todo.pop()
        delta[p]=tuple(tuple(machines[i][0][2*p[i]+c] for i in range(2))
                       for c in (0,1))
        for t in delta[p]:
            if t not in seen:
                seen.add(t)
                todo.append(t)
    accept={s:all((machines[i][1]>>s[i])&1 for i in range(2)) for s in seen}
    core=quotient(delta,accept)
    live={s for s in seen if accept[s]}
    while True:
        prev=len(live)
        live.update(s for s in seen if any(t in live for t in delta[s]))
        if len(live)==prev:
            break
    nonempty=core-int(live!=seen)
    # Keep distinct rejecting states until minimization.
    # Actions 0,1,commit,abort. Read-only probes would add identity transitions.
    graph={}
    labels={}
    for s in seen:
        mask=sum((1-((machines[i][1]>>s[i])&1))<<i for i in range(2))
        graph[s]=delta[s]+(mask,3)
        graph[mask]=(mask,)*4
        graph[3]=(3,)*4
    for s in graph:
        labels[s]=frozenset(active_support(words(3,2,s if isinstance(s,int) else 3)))
    size=quotient(graph,labels)
    assert size==1+nonempty+int(bool(live))
    return size


def bits(m):
    trans={-1:(),-2:()}
    for s in range(1<<m):
        writes=tuple((s&~(1<<i)) | (b<<i) for i in range(m) for b in (0,1))
        tests=tuple(-1 if s>>i&1 else -2 for i in range(m))
        trans[s]=writes+tests+(-1,-2)
    for s in (-1,-2):
        trans[s]=(s,)*(3*m+2)
    size=quotient(trans,{s:s==-1 for s in trans})
    assert size==2**m+2
    return size


if __name__=='__main__':
    assert __debug__
    settings=0
    for g,m in product(range(2,5),range(1,3)):
        for mask in range(1<<m):
            assert best(g,m,mask)==[floor(g,k) if mask else 1 for k in range(g+1)]
            settings+=g+1
    machines=list(product(product((0,1),repeat=4),range(4)))
    counts={}
    for pair in product(machines,repeat=2):
        q=two_dfas(pair)
        counts[q]=counts.get(q,0)+1
    print(json.dumps(dict(budget_instances=settings,dfa_pairs=sum(counts.values()),
            sizes=counts,bit_register={m:bits(m) for m in range(1,13)}),indent=2))
