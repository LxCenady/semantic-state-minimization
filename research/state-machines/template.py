"""Graph reduction with one fixed eight-state receiver, three-bit budget,
two messages per step, thirty actions, four output symbols.

World names carry no information to the decoder. Aliases are tested by
greatest simulation. Functional assignments use independent search.
"""
from itertools import combinations, product
import json
from fdsm import World, minimize
from covers import check

V,E,D,T=range(4)
OUT=tuple("VVVEEEDT")
anchors=tuple(combinations(range(9),2))
sel={f'{u}/{v}':(u,v) for u,v in anchors if u//3!=v//3}
assert len(sel)==27


def template():
    """This receiver has no reference to the input graph."""
    d={}
    for s in range(8):
        for name,(u,v) in sel.items():
            if s>=6:
                row=(s,)
            elif s%3==u//3:
                row=(6,3)
            elif s%3==v//3:
                row=(6,0)
            else:
                row=(6,)
            d[s,name]=row
        i=s%3
        d[s,'src']=(i,6) if 3<=s<6 else (s,)
        d[s,'dst']=((i+1)%3,(i+2)%3) if 3<=s<6 else (s,)
        d[s,'clock']=(7,) if s<6 else ((6,) if s==6 else (6,7))
    return d


def instance(n,edges):
    # 0..8 V anchors, 9..17 E anchors, free vertices and edge worlds,
    # one D, and a tail of T worlds. Tail length makes all futures distinct.
    count=18+n+len(edges)
    sink=count
    identity=list(range(2*count+1))
    out="V"*9+"E"*9+"V"*n+"E"*len(edges)+"D"+"T"*count
    cols={}
    for name,(u,v) in sel.items():
        col=[sink]*count+identity[count:]
        col[u]=col[u+9]=9
        col[v]=col[v+9]=0
        cols[name]=tuple(col)
    src=identity.copy()
    dst=identity.copy()
    for i in range(3):
        j=9+3*i
        src[j:j+3]=[3*i,sink,sink]
        dst[j:j+3]=[3*((i+1)%3),3*((i+2)%3),3*((i+1)%3)]
    for k,(u,v) in enumerate(edges):
        src[18+n+k]=18+u
        dst[18+n+k]=18+v
    cols['src'],cols['dst']=tuple(src),tuple(dst)
    cols['clock']=tuple(list(range(count+1,2*count+1))+[sink]+list(range(count,2*count)))
    return World(tuple(map(str,identity)),tuple(out),cols)


def greatest(w,r,d):
    """Largest forward simulation. Resulting sets can be empty."""
    choices=[{s for s,y in enumerate(r) if y==o} for o in w.see]
    changed=True
    while changed:
        changed=False
        for x,cell in enumerate(choices):
            for s in tuple(cell):
                if any(choices[col[x]].isdisjoint(d[s,a]) for a,col in w.move.items()):
                    cell.remove(s)
                    changed=True
    return choices


def protocol(w,r,d,choices):
    if not all(choices):
        raise ValueError('not total')
    enc={}
    for x,tags in enumerate(choices):
        for s in tags:
            for a,col in w.move.items():
                enc[s,a,x]=next(i for i,t in enumerate(d[s,a]) if t in choices[col[x]])
    return dict(cells=[[x for x,R in enumerate(choices) if s in R] for s in range(len(r))],
                read=r,start=list(map(min,choices)),encode=enc,decode=d)


def functional(w,d,domains):
    # Branch only on unresolved symbols. Build unary and binary constraints
    # directly from the machine tables. No graph or source labels as advice.
    values=[next(iter(D)) if len(D)==1 else None for D in domains]
    todo=[x for x,t in enumerate(values) if t is None]
    edges=[set() for _ in w.names]
    for a,col in w.move.items():
        for x,y in enumerate(col):
            if values[x] is None or values[y] is None:
                edges[x].add((x,a,y))
                edges[y].add((x,a,y))
            elif values[y] not in d[values[x],a]:
                return None
    def rec(j):
        if j==len(todo):
            return list(values)
        k=todo[j]
        for s in sorted(domains[k]):
            values[k]=s
            for x,a,y in edges[k]:
                if values[x] is not None and values[y] is not None and values[y] not in d[values[x],a]:
                    break
            else:
                ans=rec(j+1)
                if ans is not None:
                    return ans
        values[k]=None
        return None
    return rec(0)


def experiment(max_n=4):
    d=template()
    result=[]
    for n in range(1,max_n+1):
        pairs=list(combinations(range(n),2))
        total=positive=checked=0
        for flags in product((0,1),repeat=len(pairs)):
            edges=[a for a,b in zip(pairs,flags) if b]
            oracle=any(all(p[u]!=p[v] for u,v in edges) for p in product(range(3),repeat=n))
            w=instance(n,edges)
            assert len(minimize(w,list(w.move))[0])==len(w.names)
            sim=greatest(w,OUT,d)
            checked+=check(w,protocol(w,OUT,d,sim),1)
            mapping=functional(w,d,sim)
            assert (mapping is not None)==oracle
            if mapping is not None:
                positive+=1
                checked+=check(w,protocol(w,OUT,d,[{x} for x in mapping]),1)
            total+=1
        result.append(dict(vertices=n,graphs=total,hist=total,canonical=positive,
                           verified_edges=checked))
    return dict(decoder_states=len(OUT),actions=len(d)//len(OUT),max_choices=max(map(len,d.values())),
                graphs=result)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--max-n',type=int,default=4,choices=range(1,6))
    print(json.dumps(experiment(cli.parse_args().max_n),indent=2))
