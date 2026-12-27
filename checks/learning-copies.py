"""Exhaust all fixed-order dictionaries for n<=4, verify cut identity and dimensions."""
from itertools import combinations
import json

def vocab(n):
    return [w for k in range(1,n+1) for w in combinations(range(n),k)]

def dictionaries(words,n):
    live=set(range(n))
    def rec(i,budget,used,chosen):
        missing=len(live-used)
        if not missing:
            yield chosen
        for j in range(i,len(words)):
            w=words[j]
            if len(w)>budget:
                break
            remaining=budget-len(w)
            new=used.union(w)
            if remaining>=len(live-new):
                yield from rec(j+1,remaining,new,chosen+(w,))
    yield from rec(0,n+2,set(),())

def accepts(D,w):
    reach={0}
    for i in range(len(w)):
        if i in reach:
            for word in D:
                if w[i:i+len(word)]==word:
                    reach.add(i+len(word))
    return len(w) in reach

def split(D):
    seen=[x for word in D for x in word]
    once={x for x in seen if seen.count(x)==1}
    cuts=[]
    pieces=[]
    for word in D:
        a=0
        for i in range(1,len(word)):
            if word[i-1] in once and word[i] in once:
                cuts.append((word[i-1],word[i]))
                pieces.append(word[a:i])
                a=i
        pieces.append(word[a:])
    return cuts,pieces

def respects(cuts,w):
    return all((x not in w and y not in w) or
               (x in w and y in w and w.index(y)==w.index(x)+1) for x,y in cuts)

def dimensions(rows,masks):
    m=len(masks)
    byword=[sum(1<<j for j,mask in enumerate(masks) if mask>>w&1)
            for w in range(len(rows))]
    vc=irr=0
    def visit(i,yes,private,patterns):
        nonlocal vc,irr
        irr=max(irr,len(private))
        if len(patterns)==1<<len(private):
            vc=max(vc,len(private))
        for j in range(i,len(rows)):
            a=byword[j]
            if yes&~a and all(p&a for p in private):
                visit(j+1,yes&a,[p&a for p in private]+[yes&~a],
                      [q for p in patterns for q in (p&a,p&~a) if q])
    visit(0,(1<<m)-1,[],[(1<<m)-1])
    return dict(VC=vc,irredundant=irr)

def check(n):
    words=vocab(n)
    families=[set() for _ in range(3)]
    count=0
    for D in dictionaries(words,n):
        count+=1
        k=sum(map(len,D))-n
        cuts,pieces=split(D)
        assert sum(len(x) for x in pieces if len(x)>1)<=6*k
        mask=0
        for i,w in enumerate(words):
            ok=accepts(D,w)
            assert ok==(accepts(pieces,w) and respects(cuts,w))
            if ok:
                mask |= 1<<i
        for t in range(k,3):
            families[t].add(mask)
    return dict(n=n,dictionaries=count,by_budget=[dimensions(words,f) for f in families])

def grid(m):
    rows=[(i,m,j) for i in range(m) for j in range(m+1,2*m+1)]
    for i,x,j in rows:
        D=[(i,x),(x,j),(x,)]+[(u,) for u in range(2*m+1) if u not in {i,x,j}]
        assert sum(map(len,D))==2*m+3
        assert [row for row in rows if not accepts(D,row)]==[(i,x,j)]
    return len(rows)

if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(exhaustive=[check(n) for n in range(1,5)],grid=grid(8)),indent=2))
