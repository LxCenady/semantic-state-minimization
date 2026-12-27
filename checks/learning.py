"""Exhaustive VC and maximum irredundant sample dimensions. Python 3.10+."""
import itertools as it
import json

def blocks(n):
    if not n:
        yield ()
        return
    for b in blocks(n-1):
        yield b+((n-1,),)
        for j,chain in enumerate(b):
            yield b[:j]+(chain+(n-1,),)+b[j+1:]

def valid(layout,w):
    return all(all((i in w)==(j in w) and (i not in w or w.index(j)==w.index(i)+1)
                   for i,j in zip(chain,chain[1:])) for chain in layout)

def test(n,fixed):
    rows=[p for k in range(1,n+1) for p in (it.combinations if fixed else it.permutations)(range(n),k)]
    layouts=set()
    for partition in blocks(n):
        orders=[[chain] if fixed else list(it.permutations(chain)) for chain in partition]
        for layout in it.product(*orders):
            layouts.add(layout)
    code=[sum(1<<j for j,l in enumerate(layouts) if valid(l,w)) for w in rows]
    all_l=(1<<len(layouts))-1
    maxirr=maxvc=count=0
    def grow(start,positive,private,classes):
        nonlocal maxirr,maxvc,count
        count+=1
        maxirr=max(maxirr,len(private))
        if len(classes)==1<<len(private):
            maxvc=max(maxvc,len(private))
        for j in range(start,len(rows)):
            c=code[j]
            if (positive&~c) and all(p&c for p in private):
                grow(j+1,positive&c,[p&c for p in private]+[positive&~c],
                     [b for a in classes for b in (a&c,a&~c) if b])
    grow(0,all_l,[],[all_l])
    assert maxvc==(n-1 if fixed or n<=2 else n)
    assert maxirr==(n-1 if fixed or n==1 else n)
    return dict(n=n,fixed=fixed,layouts=len(layouts),rows=len(rows),irredundant_samples=count,VC=maxvc,dimension=maxirr)

if __name__=="__main__":
    assert __debug__
    print(json.dumps([test(n,fixed) for fixed in [True,False] for n in range(1,6 if fixed else 5)],indent=2))
