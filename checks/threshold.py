"""Direct comparison of first-benefit thresholds. No external packages."""
import json
from itertools import combinations
from collections import Counter


def formula(rows):
    # Recover forced paths first, without assuming that atoms are singletons.
    ids=set().union(*rows)
    def before(x,y):
        return any(x in s and s[s.index(x)+1:s.index(x)+2]!=(y,) for s in rows)
    def after(x,y):
        return any(y in s and (not s.index(y) or s[s.index(y)-1]!=x) for s in rows)
    links={x:y for x in ids for y in ids if x!=y and not before(x,y) and not after(x,y)}
    start=ids-set(links.values())
    blocks={}
    for x in start:
        a=x
        width=1
        while a in links:
            a=links[a]
            width+=1
        blocks[x]=width
    compact=[tuple(i for i in s if i in start) for s in rows]
    price=min((blocks[x]*any(x in s and s[s.index(x)+1:s.index(x)+2]!=(y,) for s in compact)
               +blocks[y]*any(y in s and (not s.index(y) or s[s.index(y)-1]!=x) for s in compact)
               for row in compact for x,y in zip(row,row[1:])),default=None)
    return price,tuple(map(len,compact))


def vocab(words,n):
    # Enumerate even vocabularies that split forced blocks. All usable words
    # must be strictly increasing. No budget > n can be needed for a first gain.
    def rec(index,missing,left,D):
        if not missing:
            yield n-left,D
        for i in range(index,len(words)):
            w=words[i]
            if len(w)>left:
                break
            new=missing.difference(w)
            if left-len(w)>=len(new):
                yield from rec(i+1,new,left-len(w),D+(w,))
    yield from rec(0,set(range(n)),2*n,())


def nrefs(w,D):
    best=[0]+[99]*len(w)
    for i in range(len(w)):
        for d in D:
            if w[i:i+len(d)]==d:
                best[i+len(d)]=min(best[i+len(d)],1+best[i])
    return best[-1]


def exhaustive(n):
    words=[w for k in range(1,n+1) for w in combinations(range(n),k)]
    tables={}
    examined=0
    for k,D in vocab(words,n):
        examined+=1
        counts=tuple(nrefs(w,D) for w in words)
        tables[counts]=min(tables.get(counts,n+1),k)
    allfamilies=(1<<len(words))-1
    # Each subfamily of the words the dictionary recognizes is feasible.
    baseline={}
    for mask in range(1,allfamilies+1):
        indices=tuple(i for i in range(len(words)) if (mask>>i)&1)
        rows=[words[i] for i in indices]
        if len(set().union(*rows))==n:
            price,counts=formula(rows)
            baseline[mask]=(indices,price,counts)
    weak={}
    strong={}
    for counts,k in tables.items():
        if k==0:
            continue
        ok=sum(1<<i for i,v in enumerate(counts) if v<99)
        mask=ok
        while mask:
            if mask in baseline:
                ix,_,base=baseline[mask]
                if any(counts[i]<v for i,v in zip(ix,base)):
                    weak[mask]=min(weak.get(mask,n+1),k)
                    if all(counts[i]<=v for i,v in zip(ix,base)):
                        strong[mask]=min(strong.get(mask,n+1),k)
            mask=(mask-1)&ok
    hist=Counter()
    for mask,(_,price,_) in baseline.items():
        assert weak.get(mask)==price==strong.get(mask),(n,mask,weak.get(mask),price,strong.get(mask))
        hist[str(price)]+=1
    return dict(n=n,vocabularies=examined,families=len(baseline),first_improvement=hist)


def gaps():
    count=0
    for m in range(1,4):
        for b in range(2,5):
            x,y=0,1+m*b
            blocks=[tuple(range(1+i*b,1+(i+1)*b)) for i in range(m)]
            candidates=[(x,)+sum((blocks[j] for j in range(m) if mask>>j&1),())+(y,)
                        for mask in range(1<<m)]
            for f in range(1,1<<len(candidates)):
                rows=blocks+[(x,),(y,)]+[s for i,s in enumerate(candidates) if f>>i&1]
                assert formula(rows)[0]==(2 if f&1 else b+1)
                count+=1
    return count


if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(small=[exhaustive(n) for n in range(1,5)],gap_cases=gaps()),indent=2))
