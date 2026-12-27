"""Finite falsification tests, Python 3.10+, no external dependencies."""
from itertools import combinations, permutations, product
from collections import defaultdict
from random import Random
import json

def partitions(xs):
    if not xs:
        yield ()
        return
    x, *tail = xs
    for p in partitions(tail):
        yield ((x,),) + p
        for i, b in enumerate(p):
            yield p[:i] + ((x,) + b,) + p[i+1:]

def legal(block, row):
    hit = tuple(x for x in row if x in block)
    return not hit or (hit == block and row.index(hit[-1])-row.index(hit[0])+1 == len(hit))

def synth(lang):
    result = []
    for label in set(lang) - {0}:
        active = False
        for i, code in enumerate(lang):
            if code == label:
                if not active:
                    result.append(set())
                result[-1].add(i)
                active = True
            elif label & code:
                active = False
    return result

def layout(n):
    rows = [tuple(i for i in range(n) if r>>i&1) for r in range(1,1<<n)]
    order = list(permutations(range(n)))
    tab = []
    for p in partitions(list(range(n))):
        forbidden = sum(1<<j for j,r in enumerate(rows) if not all(legal(b,r) for b in p))
        tab.append((p,forbidden))
    cand = {i: sum(1<<j for j,r in enumerate(rows) if i in r) for i in range(n)}
    pairs = list(combinations(range(n),2))
    orientations = [sum(1<<j for j,(x,y) in enumerate(pairs) if p.index(x)<p.index(y)) for p in order]
    cache = {}
    tests = 0
    for mask in range(1<<len(rows)):
        L = [mask & cand[i] for i in range(n)]
        blocks = synth(L)
        for p,bad in tab:
            if mask & bad:
                continue
            tests += 1
            assert all(not L[b[0]] or any(set(b)<=g for g in blocks) for b in p)
        assert all(legal(tuple(sorted(g)),r) for g in blocks for j,r in enumerate(rows) if mask>>j&1)
        edges = sum(1<<j for j,(x,y) in enumerate(pairs) if L[x]&L[y])
        if edges not in cache:
            cache[edges] = len({e&edges for e in orientations})
        # Directly group all possible orders by their projected streams.
        sig = {tuple(tuple(i for i in p if i in row) for j,row in enumerate(rows) if mask>>j&1) for p in order}
        assert len(sig)==cache[edges]
    return dict(keys=n, families=1<<len(rows), legal_partitions_checked=tests,orders=len(order))

def bits(mask):
    while mask:
        x=mask&-mask
        yield x
        mask ^= x

def choose(mask,k):
    for s in combinations(bits(mask),k):
        yield sum(s)

def reduce_rows(rows,n,k):
    # Deterministic greedy alternative to the tensor basis in the note.
    full=(1<<n)-1
    D,base=rows[0]
    out=full^D
    kept={0}
    seen=set()
    for j,(wild,one) in enumerate(rows):
        J=(base^one)&out&~wild
        if J.bit_count()>2*k:
            return {0,j}
        Z=(wild&out)|J
        for t in range(k+2):
            for T in choose(D&~wild,t):
                for b in range(k+2-t):
                    a=k+1-t-b
                    for B in choose(J,b):
                        for r in range(a,k+1):
                            for R in choose(out&~B,r):
                                for A in choose(R&~Z,a):
                                    key=(T,T&one,b,R,A)
                                    if key not in seen:
                                        seen.add(key)
                                        kept.add(j)
    return kept

def mask_of(n,k,row):
    wild,one=row
    return sum(1<<x for x in range(1<<n) if ((x^one)&~wild).bit_count()<=k)

def check_reduce():
    rng=Random(73921)
    counts=[]
    for n in range(3,9):
        for k in range(3):
            for _ in range(40):
                rows=[]
                center=rng.randrange(1<<n)
                for j in range(30):
                    wild=rng.randrange(1<<n)
                    one=center ^ sum(rng.sample([1<<i for i in range(n)],rng.randrange(k+1)))
                    rows.append((wild,one&~wild))
                if rng.randrange(2):
                    rows.append((0,center^((1<<n)-1)))
                keep=reduce_rows(rows,n,k)
                def intersect(ids):
                    ans=(1<<(1<<n))-1
                    for j in ids:
                        ans &= mask_of(n,k,rows[j])
                    return ans
                assert intersect(keep)==intersect(range(len(rows)))
                counts.append((len(rows),len(keep)))
    return dict(instances=len(counts), input_rows=sum(i for i,j in counts), retained_rows=sum(j for i,j in counts))

def helly(n,k,d):
    full=(1<<(1<<n))-1
    masks=sorted({mask_of(n,k,(w,v)) for w in range(1<<n) if w.bit_count()<=d
                  for v in range(1<<n) if not w&v}-{full})
    stats=[0,0,0]
    def walk(start,common,private):
        stats[0]=max(stats[0],len(private))
        if not common:
            stats[1]=max(stats[1],len(private))
            stats[2]+=1
            return
        for i in range(start,len(masks)):
            s=masks[i]
            if common&~s and all(p&s for p in private):
                walk(i+1,common&s,[p&s for p in private]+[common&~s])
    walk(0,full,[])
    return dict(n=n,k=k,d=d,max_irredundant=stats[0],helly=stats[1],minimal_conflicts=stats[2])

if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(layout=layout(4), reduction=check_reduce(),
        conflicts=[helly(n,k,d) for n,k in [(3,0),(3,1),(3,2),(4,2)] for d in range(n-k)]),indent=2))
