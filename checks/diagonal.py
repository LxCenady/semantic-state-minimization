"""Construct and refute covers of [n]^n by Cartesian products omitting one letter.

A potential cover is a list of n+p rows. In each column, matching a row's
letter excludes it as a possible box for the queried word. Store only the
nonsingleton classes of this partition. Entries below are sets of row IDs.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations,islice
from math import comb


def weight(t):
    return Q(1,t) if t else Q(3)


def trace_counts(sizes):
    """Number by cardinality of subsets satisfying every greedy tail bound."""
    old = [1]
    for h in reversed(sizes):
        assert h>=2
        new = [sum(cnt*comb(h,k-j) for j,cnt in enumerate(old) if j<=k) for k in range(h+1)]
        assert sum(v*weight(i) for i,v in enumerate(new))<=(
            2**(h-1)*sum(v*weight(i) for i,v in enumerate(old)))
        old = new
    return old


def limit(p):
    return (p-1)+12*p*p*(1<<p)


def excess(blocks):
    return sum(len(b)-1 for b in blocks)


def partial_valid(parts,p,chosen):
    seen = set()
    hit = set()
    for j,block in chosen:
        if j in seen or block not in parts[j]:
            return False
        seen.add(j)
        hit.update(block)
    return len(hit)-len(seen)>=p


def validate(parts,p):
    assert p>=1 and parts
    N = len(parts)+p
    for classes in parts:
        assert excess(classes)>=p
        used = set()
        for block in classes:
            assert len(block)>=2 and not used.intersection(block)
            assert all(0<=r<N for r in block)
            used.update(block)


def retained(options,p):
    """Keep colors that can substitute for a class in a fresh column."""
    keep = set()
    for core,by_tip in options.items():
        a = len(core)
        assert a>=1
        if None in by_tip:
            assert a>=2
            keep.update(by_tip[None][:(p-1)//(a-1)+1])
        tips = [u for u in by_tip if u is not None]
        k = (p-1)//a+1
        if len(tips)>=p+k:
            for tip in tips[:p+k]:
                keep.add(by_tip[tip][0])
        else:
            for tip in tips:
                keep.update(by_tip[tip][:k])
    return keep


def obstruction(parts,p):
    """Return a partial blocker, or a size bound if the reduction exhausts columns.

    A size bound is inconclusive for the individual instance. Every input
    with n > limit(p) is guaranteed to return a blocker.
    """
    validate(parts,p)
    live = set(range(len(parts)))
    T = set()
    path,steps = [],[]
    while live:
        h,i,b = max(((len(b-T),i,b) for i in live for b in parts[i]),
                    key=lambda z:(z[0],-z[1]))
        if h<2:
            break
        path.append((i,b))
        steps.append(b-T)
        T.update(b)
        live.remove(i)
        if len(T)-len(path)>=p:
            assert partial_valid(parts,p,path)
            return "greedy",path
    assert len(path)<p
    def tag(b):
        tail = b-T
        assert len(tail)<=1
        return frozenset(b&T),next(iter(tail),None)
    options = defaultdict(lambda:defaultdict(list))
    for i in sorted(live):
        for b in parts[i]:
            core,tip = tag(b)
            options[core][tip].append(i)
    keep = retained(options,p)
    fresh = live-keep
    if not fresh:
        sizes = list(map(len,steps))
        census = trace_counts(sizes)
        charge = sum(weight(len(A)) for A in options)
        assert charge<=sum(v*weight(i) for i,v in enumerate(census))
        assert len(live)<=8*p*p*charge
        assert len(parts)<=limit(p)
        return "bound",sizes
    target = min(fresh)
    palette = []
    for b in sorted(parts[target],key=len,reverse=True):
        palette.append(b)
        if excess(palette)>=p:
            break
    assert 1<=len(palette)<=p and excess(palette)>=p
    tips = {x for b in palette if (x:=tag(b)[1]) is not None}
    used = set()
    chosen = []
    for j,b in enumerate(palette):
        core,tip = tag(b)
        assert j*(len(b)-1)<p
        if tip is not None:
            tips.remove(tip)
        # Any substitute works provided it avoids all reserved or used tips.
        choices = options[core]
        new_tip,i = next((u,v) for u,cols in choices.items() for v in cols
                         if (u is None)==(tip is None) and u not in tips and v not in used)
        out = core
        if new_tip is not None:
            out = core|{new_tip}
            tips.add(new_tip)
        chosen.append((i,out))
        used.add(i)
    assert partial_valid(parts,p,chosen)
    return "exchange",chosen


def representatives(parts,p,chosen):
    """Turn a partial blocker into one selected row per column."""
    assert partial_valid(parts,p,chosen)
    covered = set()
    ids = [None]*len(parts)
    for i,b in chosen:
        ids[i] = min(b)
        covered.update(b)
    rest = iter(sorted(set(range(len(parts)+p))-covered))
    for j,r in enumerate(ids):
        if r is None:
            ids[j] = next(rest,0)
    assert next(rest,None) is None
    return ids


def columns(rows):
    groups = []
    for col in zip(*rows,strict=True):
        cells = defaultdict(set)
        for i,x in enumerate(col):
            cells[x].add(i)
        groups.append(tuple(frozenset(v) for v in cells.values() if len(v)>1))
    return tuple(groups)


def missing(rows):
    n = len(rows[0])
    p = len(rows)-n
    if p<=0:
        return tuple(rows[j][j] if j<len(rows) else 0 for j in range(n))
    mode,partial = obstruction(columns(rows),p)
    if mode=="bound":
        return None
    chosen = representatives(columns(rows),p,partial)
    w = tuple(rows[i][j] for j,i in enumerate(chosen))
    assert all(any(x==y for x,y in zip(r,w,strict=True)) for r in rows)
    return w


def binary_height(n):
    h = 4
    while comb(h-1,h//2-1)<n:
        h += 1
    return h


def binary_core(n):
    h = binary_height(n)
    return h,[frozenset((0,)+v) for v in islice(combinations(range(1,h),h//2-1),n)]


def construction(n):
    """Explicit diagonal upper bound from a binary strength-two array."""
    assert n>=2
    h,sets = binary_core(n)
    return ([tuple(int(i in block) for block in sets) for i in range(h)]
            + [(a,)*n for a in range(2,n)])


def ordinary_extensions(parts,p,chosen):
    """Give more than n+p blockers when n >= 2p+2 ceil(log2(n+p+1)).

    A repeated class is an actual set of row IDs. A tuple of IDs, one
    per column, specifies a word by reading the matching row in that column.
    This routine uses the bounded-class case of the proof.
    """
    n,N = len(parts),len(parts)+p
    L = N.bit_length()
    assert n>=2*p+2*L and len(chosen)<=p and partial_valid(parts,p,chosen)
    assert all(len(b)<=p+L for col in parts for b in col)
    classes = [{v:min(b) for b in col for v in b} for col in parts]
    covered = set()
    result = [None]*n
    for j,b in chosen:
        result[j] = min(b)
        covered.update(b)
    cols = [j for j,v in enumerate(result) if v is None]
    rest = sorted(set(range(N))-covered)
    rest.extend(sorted(covered)[:len(cols)-len(rest)])
    assert len(cols)==len(rest)
    def rec(depth,available):
        if depth==L:
            for j,u in zip(cols[L:],available,strict=True):
                result[j] = classes[j].get(u,u)
            yield tuple(result)
            return
        j = cols[depth]
        cand = {classes[j].get(u,u):u for u in available}
        assert len(cand)>=2
        for a,x in islice(cand.items(),2):
            result[j] = a
            yield from rec(depth+1,[v for v in available if v!=x])
    return rec(0,rest)
