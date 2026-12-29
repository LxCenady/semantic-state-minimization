"""Independent small-stream checks and symbolic certificates for count_compile."""
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
import json
import random

from count_compile import (Query, Family, unit, boolean_table, extend_map,
                           dot, support, basis, isl, names, relation, form)
from count_runtime import bump, serialize, deserialize

def check(condition,label):
    if not condition:
        raise AssertionError(label)

def rejects(thunk):
    try:
        thunk()
    except ValueError:
        return
    raise AssertionError("Expected rejection")

def priority(m):
    p=[f"p{i}" for i in range(m)]
    d=[f"d{i}" for i in range(m)]
    higher="0"
    wins=[]
    for i in reversed(range(m)):
        wins.append(f"({higher}=0 and {p[i]}>{d[i]})")
        higher+=f"+{p[i]}+{d[i]}"
    win="("+" or ".join(wins)+")"
    return "{ ["+",".join(p+d)+"] -> [z] : (z=1 and "+win+") or (z=0 and not "+win+") }"

def alarm(x):
    m=len(x)//2
    for i in reversed(range(m)):
        if x[i]+x[m+i]:
            return (int(x[i]>x[m+i]),)
    return (0,)

def switch(k):
    return "{ [x,y] -> [z] : (x+y<%s and z=x) or (x+y>=%s and z=x+y) }"%(k,k)

def fits_table(table,n,A):
    """Direct row-span test independent of the compiled query."""
    for row in table:
        J=[i for i in range(n) if row[i] is not None]
        reduced=[tuple(a[i] for i in J) for a in A]
        r=tuple(row[i] for i in J)
        if len(basis(reduced+[r],len(J)))>len(basis(reduced,len(J))):
            return False
    return True

def check_rows(g):
    table=g.table()
    for S,rows in g.ann.items():
        def restrict(row):
            return tuple(x if S>>j&1 else 0 for j,x in enumerate(row))
        eligible=[r for r in table if all(r[i] is not None for i in range(g.n) if S>>i&1)]
        inherited=[r for r in eligible if sum(x is not None for x in r)>S.bit_count()]
        check(basis([restrict(r) for r in eligible],g.n)==basis(rows,g.n),"face lost")
        check(len(eligible)-len(inherited)==len(rows)-len(basis(
              [restrict(r) for r in inherited],g.n)),"unnecessary row")
    return len(table)

def trial(name,f,answer,expected,horizon,A=None):
    q=Query(f)
    full=q.complete()
    sparse=q.sparse()
    g=Family(q)
    check((g.q,g.modulus,g.threshold)==expected,(name,g.q,g.modulus,g.threshold))
    check(g.q==full.q==sparse.q,name)
    if A is None:
        A=[unit(q.n,i) for i in range(q.n)]
    adaptive,fixed=g.adaptive(),g.fixed(A)
    machines=tuple(deserialize(serialize(m)) for m in (full,sparse,adaptive,fixed))
    cases=0
    maxsteps=0
    seen=set()
    for N in range(horizon+1):
        for u in product(range(q.n),repeat=N):
            cases+=1
            raw=(0,)*q.n
            ss=[m.start() for m in machines]
            cost=[0,0]
            for i in u:
                raw=bump(raw,i)
                for j,m in enumerate(machines):
                    if j<2:
                        ss[j],d=m.step_cost(ss[j],i)
                        cost[j]+=d
                    else:
                        ss[j]=m.step(ss[j],i)
            out=answer(raw)
            for j,m in enumerate(machines):
                check(m.read(ss[j])==out,(name,j,u,out,ss[j],m.read(ss[j])))
                if j<2:
                    check(cost[j]<=dot(raw,m.weight),(name,u,"potential"))
                    check(m.pack(m.unpack(ss[j]))==ss[j],(name,u,"packing"))
            check(full.unpack(ss[0])==full.normalize(raw)[0],(name,u,"order"))
            seen.add(ss[0])
            maxsteps=max(maxsteps,*cost)
        check(len(seen)==full.count(N),(name,N,len(seen),full.count(N)))
    return dict(query=name,words=cases,N=horizon,q=g.q,M=g.modulus,B=g.threshold,
                rows=check_rows(g),rules=[len(full.rules),len(sparse.rules)],
                exact_states=len(seen),max_path_rewrites=maxsteps)

def examples():
    trials=[
        ("constant","{[x]->[y]: y=1}",lambda _: (1,),(0,1,0),10,[]),
        ("identity","{[x,y]->[a,b]: a=x and b=y}",lambda x:x,(2,1,0),6),
        ("gate","{[x,y]->[a,b]: b=y and ((y=0 and a=x) or (y>0 and a=0))}",
         lambda x:(x[0] if x[1]==0 else 0,x[1]),(1,1,1),7),
        ("signed","{[x,y]->[a,b]: a=floor((x-y)/3) and b=x mod 2}",
         lambda x:((x[0]-x[1])//3,x[0]%2),(1,2,0),8,[(Q(2,3),Q(-2,3))]),
        ("coupled","{[x,y]->[a,b]: a=2*x+3*y and b=x mod 6}",
         lambda x:(2*x[0]+3*x[1],x[0]%6),(1,2,0),7,[(2,3)]),
        ("two-residues","{[x,y]->[a,b]: a=x mod 4 and b=(x+y) mod 6}",
         lambda x:(x[0]%4,sum(x)%6),(0,12,0),8,[]),
        ("threshold","{[x]->[z] : (x<3 and z=0) or (x>=3 and z=1)}",
         lambda x:(int(x[0]>=3),),(0,1,3),15,[]),
        ("switch",switch(6),lambda x:(x[0] if sum(x)<6 else sum(x),),(1,1,3),8,[(1,1)]),
        ("five-rows","{[x,y,z]->[a,b,c]: c=z and (((x=0 or y=0 or z=0) and a=x and b=y)"
         " or (x>0 and y>0 and z>0 and a=0 and b=0))}",
         lambda x:x if 0 in x else (0,0,x[2]),(2,1,1),5),
        ("joint","{[x,y,z]->[a,b]: a=(x+y) mod 2 and b=x-y+z}",
         lambda x:((x[0]+x[1])%2,x[0]-x[1]+x[2]),(1,2,0),5,[(1,-1,1)]),
        ("quantified","{[x,y]->[z]: (exists t: 2*t=x and z=y) or "
         "(exists t: 2*t+1=x and z=0)}",lambda x:(0 if x[0]%2 else x[1],),
         (1,2,0),7,[(0,1)])]
    for m in (1,2,3):
        A=[unit(m,i)+tuple(-a for a in unit(m,i)) for i in range(m)]
        trials.append(("priority-"+str(m),priority(m),alarm,(1,1,int(m>1)),7-m,A))
    return [trial(*args) for args in trials]

def costs():
    records=[]
    for k in [1,2,3,4,8,16,32,64,128,256]:
        f=Query(switch(k))
        sparse=f.sparse()
        exact=f.complete()
        g=Family(f)
        h=10*k
        check(exact.count(h)==k*(k+1)//2+h-k+1,"switch count")
        check(len(sparse.rules)==1 and len(exact.rules)==k,"switch size")
        checks=[(m,g.least_threshold(m)) for m in sorted({1,2,k,2*k})]
        check(all(b==max(0,(k-m+1)//2) for m,b in checks),"threshold frontier")
        records.append(dict(K=k,exact_rules=len(exact.rules),sparse_rules=len(sparse.rules),
                            thresholds=checks,N=h,exact_states=exact.count(h)))
    return records

def maps():
    count=0
    tables=[
        ((1,None),(0,1)), ((1,None),(None,-2)), ((0,0),),
        ((Q(1,3),None),(0,-5)), ((1,2),(2,4)), ((1,2),(3,4)),
        ((-2,1),(None,1)), ((None,0),(Q(-1,7),Q(3,5))),
        ((1,None,None),(0,1,None),(0,0,1))]
    for P in tables:
        n=len(P[0])
        q,p=boolean_table(P,n)
        g=Family(q)
        check_rows(g)
        for S in range(1<<n):
            # The face spaces restricted to ordinary letters must coincide.
            V=[]
            for row in P:
                if all(a is not None for j,a in enumerate(row) if S>>j&1):
                    V.append(tuple(a if S>>j&1 else 0 for j,a in enumerate(row))+(0,)*len(p))
            check(basis(V,g.n)==basis(g.ann[S],g.n),"changed face")
        check(g.q==max(len(g.ann[S]) for S in range(1<<n)),"changed degree")
        d=2 if n==2 else 1
        for k in range(d+1):
            for flat in product((-1,0,1),repeat=n*k):
                A=tuple(flat[j*n:(j+1)*n] for j in range(k))
                lift=extend_map(A,p)
                obstruction=g.obstruction(lift)
                check(fits_table(P,n,A)==(obstruction is None),(P,A))
                if obstruction:
                    S,v,r=obstruction
                    check(not (support(v)&~S) and all(dot(a,v)==0 for a in lift)
                          and dot(r,v)!=0,"invalid obstruction")
                count+=1
    return dict(tables=len(tables),map_tests=count)

def negative():
    rejects(lambda:Query("{[x]->[y]: x>0 and y=1}"))
    rejects(lambda:Query("{[x]->[y]: y=0 or y=1}"))
    rejects(lambda:Query("[p]->{[x]->[y]:y=x+p}"))
    q=Query("{[x]->[y]: y=x mod 3}")
    bad=q.complete()
    rejects(lambda:q.verify_rules(replace(bad,rules=()),0))
    rejects(lambda:q.verify_rules(replace(bad,rules=(((3,),(1,)),)),0))
    rejects(lambda:Family(q).least_threshold(2))
    rejects(lambda:Family(Query(priority(2))).fixed([(1,1,-1,-1)]))
    rejects(lambda:Family(Query(priority(2))).fixed([(1.,0,0,0)]))
    rejects(lambda:Query(switch(5)).sparse().count(7))
    return 9


def generated():
    """Coupled congruences, signs and floor divisions. Seed includes a lexmin regression."""
    seed=20261228
    r=random.Random(seed)
    queries=20
    words=0
    comparisons=0
    for index in range(queries):
        n=r.randrange(1,4)
        X=names(n,"x")
        a=tuple(r.randrange(-3,4) for _ in X)
        b=tuple(r.randrange(-3,4) for _ in X)
        c=r.randrange(-4,5)
        m=r.randrange(2,6)
        typ=index%4
        t=form(a,X)+f"+({c})"
        y=form(b,X)
        spec=[
            [f"r=floor(({t})/{m})",f"s=({y}) mod {m}"],
            [f"(({t}>=0 and r=1) or ({t}<0 and r=0))",f"s=({y}) mod {m}"],
            [f"(({y}) mod 2=0 and r=floor(({t})/{m})) or "
             f"(({y}) mod 2=1 and r=floor(({t})/{m})+1)"],
            [f"(({t}>{m} and r={y}) or ({t}<={m} and r=0))",f"s={t}"]][typ]
        graph=relation(X,("r",) if typ==2 else ("r","s"),spec)
        query=Query(graph)
        g=Family(query)
        variants=[query.complete(),query.sparse(),g.adaptive(),g.fixed((a,b))]
        check(len({v.q for v in variants[:3]})==1,("degree",index))
        machines=[deserialize(serialize(v)) for v in variants]
        for _ in range(8):
            states=[v.start() for v in machines]
            x=(0,)*n
            for _ in range(64):
                i=r.randrange(n)
                x=bump(x,i)
                value=dot(a,x)+c
                side=dot(b,x)
                target=[(value//m,side%m),(int(value>=0),side%m),
                        (value//m+side%2,),(side if value>m else 0,value)][typ]
                for j,machine in enumerate(machines):
                    states[j]=machine.step(states[j],i)
                    check(machine.read(states[j])==target,(index,str(graph),x,j,target))
                    comparisons+=1
            words+=1
    return dict(seed=seed,queries=queries,words=words,length=64,answer_checks=comparisons)

if __name__=="__main__":
    examples_run=examples()
    print(json.dumps(dict(islpy=isl.__version__,streams=sum(x["words"] for x in examples_run),
              cases=examples_run,switch=costs(),boolean_tables=maps(),rejections=negative(),
              generated=generated()),
              indent=2))
