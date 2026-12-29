"""Independent small-instance verification of the class and suffix constructions."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
import json
from random import Random
from map_core import kernel, shrink
from map_spectrum import bit, equivalents, evaluate, faces, probes, separate, unit


def require(ok,case):
    if not ok:
        raise AssertionError(case)


def full_search(n,table):
    # Consider every legal coordinate choice, including redundant constraints.
    # Work directly with subspaces, not the branch-and-bound output.
    ss = faces(n)
    core = {s:shrink(n,table,s)[0][-1] for s in ss}
    fixed = [s for s in ss if core[s] == s]
    options = [(s,tuple(i for i in s if i not in core[s])) for s in ss if core[s]!=s]
    best = n
    count = 0
    for sel in product(*(choice for _,choice in options)):
        count += 1
        for s in ss:
            # A direction must satisfy every stable superset's constraints.
            rows = [r for r in table if any(set(s)<=set(t) and all(r[i] is not None for i in t)
                                            for t in fixed)]
            rows.extend(unit(n,t,i) for ((t,_),i) in zip(options,sel,strict=True))
            if not kernel(n,rows,s):
                best = min(best,len(s))
                break
    return best, max(len(s) for s,c in core.items() if not c), count


def main():
    rng = Random(834)
    stats = dict(tables=0,pin_assignments=0,interpolations=0,pairs=0,face_probes=0,
                 differing_support=0)
    for n in range(4):
        masks = faces(n)
        rows = list(product((None,0,1,-1),repeat=n))
        tables = [()]+[(r,) for r in rows]
        if n <= 2:
            tables.extend(combinations_with_replacement(rows,2))
        else:
            tables.extend(tuple(rng.choices(rows,k=k)) for k in range(2,6) for _ in range(8))
            tables.append(((Q(1,7),Q(-2,3),0),(0,None,0)))
        for table in tables:
            stats["tables"] += 1
            a,b,count = full_search(n,table)
            stats["pin_assignments"] += count
            out = equivalents(n,table)
            require(set(out)==set(range(a,b+1)),(n,table,a,b,out))
            stats["interpolations"] += len(out)
            xs = list(product(range(3),repeat=n))
            for x,y in product(xs,repeat=2):
                stats["pairs"] += 1
                s = {i for i in range(n) if x[i]}
                t = {i for i in range(n) if y[i]}
                z = separate(table,x,y)
                require((z is None)==(s==t and evaluate(table,x)==evaluate(table,y)),
                        (n,table,x,y,z))
                if s!=t:
                    stats["differing_support"] += 1
                if z is not None:
                    require(sum(z)<=(4*n+10)*(1+sum(x)+sum(y)),(x,y,z))
                # Check the two probes for each permissible common face.
                for f in masks:
                    if not s|t <= set(f):
                        continue
                    stats["face_probes"] += 1
                    rows_ok = all(sum(row[i]*(x[i]-y[i]) for i in f)==0 for row in table
                                  if all(row[i] is not None for i in f))
                    values = [(bit(table,tuple(i+j for i,j in zip(x,z))),
                               bit(table,tuple(i+j for i,j in zip(y,z))))
                              for z in probes(f,x)]
                    require(all(i==(len(f)%2==0) for i,_ in values) and
                            all(i==j for i,j in values)==rows_ok,(table,x,y,f,values))
    stats["injective_class"] = {}
    for n in range(1,6):
        fixed = [unit(n,range(n),i) for i in range(n)]
        keys = sorted(equivalents(n,fixed))
        require(keys==list(range(1,n+1)),(n,keys))
        stats["injective_class"][str(n)] = keys
    print(json.dumps(stats,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
