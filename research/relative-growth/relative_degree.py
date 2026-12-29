"""Reference extractor for RelativeGrowth on total Presburger count queries.

Dependencies: ../../requirements-isl.txt and the existing count compiler.
Only deterministic examples or explicitly supplied local formulae are run.
This is an exact-arithmetic prototype. ISL and this extractor are outside Lean.
"""
import argparse
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"checks"))
from count_compile import Query, basis, form, orthogonal, point, relation, space


def contexts(n, mask, *families):
    # Every previously discovered witness is valid on an upward orthant.
    # Each box is represented by its least element.
    grid = []
    for i in range(n):
        values = {0}
        if not (mask >> i & 1):
            values.update(b[i] for family in families for b, _ in family)
        s = sorted(values)
        grid.append(list(zip(s, s[1:]+[None])))
    for box in product(*grid):
        yield tuple(v for v, _ in box), tuple(e for _, e in box)


def enabled(family, b):
    return [v for c,v in family if all(x <= y for x,y in zip(c,b,strict=True))]


def separate(query, mask, family):
    X,Y,n = query.X,query.Y,query.n
    for b,end in contexts(n,mask,family):
        rows = enabled(family,b)
        checks = []
        for i in range(n):
            if mask >> i & 1:
                continue
            checks += [f"{X[i]}={Y[i]}", f"{X[i]}>={b[i]}"]
            if end[i] is not None:
                checks.append(f"{X[i]}<{end[i]}")
        # All same-old pairs outside the currently known rational span.
        kernel = [f"{form(r,X)}={form(r,Y)}" for r in orthogonal(rows,n)]
        pairs = query.eq.intersect(relation(X,Y,checks)).subtract(relation(X,Y,kernel))
        if not pairs.is_empty():
            row = point(pairs.wrap().flatten().lexmin().sample_point(),2*n)
            x,y = row[:n],row[n:]
            c = tuple(0 if mask >> i & 1 else x[i] for i in range(n))
            v = tuple(a-b for a,b in zip(x,y,strict=True))
            if len(basis(rows+[v],n)) <= len(basis(rows,n)):
                raise ArithmeticError("non-progressing witness")
            return (c,v), (x,y)
    return None


def extract(query):
    # Dickson's lemma rules out an infinite sequence of new witnesses:
    # on a nondecreasing subsequence each vector raises the dimension.
    out = []
    for mask in range(1 << query.n):
        family,proof = [],[]
        while (fresh := separate(query,mask,family)) is not None:
            item,pair = fresh
            family.append(item)
            proof.append(pair)
        out.append((family,proof))
    return out


def compare(old, new, a, b):
    if old.n != new.n:
        raise ValueError("ordered alphabets differ")
    n = old.n
    best,plain,examined = -1,0,0
    for mask, ((first,_),(second,_)) in enumerate(zip(a,b,strict=True)):
        for c,_ in contexts(n,mask,first,second):
            left = basis(enabled(first,c),n)
            right = basis(enabled(second,c),n)
            d = len(basis(left+right,n))-len(right)
            examined += 1
            if not any(c):
                plain = max(plain,d)
            if d > best:
                best = d
                witness = dict(offset=c,face=[i for i in range(n) if mask>>i & 1],
                               old_basis=left,new_basis=right)
    return dict(degree=best, unshifted_only=plain,
                free=old.eq.is_subset(new.eq), cells=examined, maximizing_cell=witness)


def normal_forms(q, N):
    # The representative of a class minimizes total mass, then lex order.
    # This calculation uses the full future relation, not a bounded suffix.
    sample = q.nat.intersect(space(q.X, ["+".join(q.X)+f"<={N}"]))
    minimum = q.nat.subtract(q.lower.domain())
    table = q.eq.intersect_domain(sample).intersect_range(minimum)
    if not table.is_single_valued() or not table.domain().is_equal(sample):
        raise ArithmeticError("not a normal form")
    out = {}
    def add(p):
        xy = point(p,2*q.n)
        out[xy[:q.n]] = xy[q.n:]
    table.wrap().flatten().foreach_point(add)
    return out


def ambiguity_sequence(x,y,N):
    buckets = {}
    values = []
    for i in range(N+1):
        for t,label in x.items():
            if sum(t)==i:
                buckets.setdefault(label,set()).add(y[t])
        values.append(max(map(len,buckets.values())))
    return values


EXAMPLES = {
    "blank": "{ [x,y] -> [0] }",
    "gate1": "{ [x,y] -> [x] : y = 0; [x,y] -> [0] : y >= 1 }",
    "gate2": "{ [x,y] -> [x] : y < 2; [x,y] -> [0] : y >= 2 }",
    "gate17": "{ [x,y] -> [x] : y < 17; [x,y] -> [0] : y >= 17 }",
    "sum": "{ [x,y] -> [x+y] }",
    "difference": "{ [x,y] -> [x-y] }",
    "parity": "{ [x,y] -> [x mod 2] }",
    "both": "{ [x,y] -> [x,y] }",
    "cap": "{ [x,y] -> [x] : x<3; [x,y] -> [3] : x>=3 }",
    "equal": "{ [x,y] -> [1] : x=y; [x,y] -> [0] : x != y }",
}


def check_example_classes(name, labels, N):
    """Independently of ISL, characterize future classes on the named examples."""
    def identity(x,y):
        if name.startswith("gate"):
            return (x,y) if y < int(name[4:]) else None
        return {"blank":(), "sum":x+y, "difference":x-y, "equal":x-y,
                "parity":x%2, "cap":min(3,x), "both":(x,y)}[name]
    forward,backward = {},{}
    for x in range(N+1):
        for y in range(N-x+1):
            manual, auto = identity(x,y), labels[x,y]
            if forward.setdefault(manual,auto)!=auto or backward.setdefault(auto,manual)!=manual:
                raise ArithmeticError(f"future classes disagree for {name}")


def suite():
    q = {k: Query(v) for k,v in EXAMPLES.items()}
    N = 20
    data = {k:extract(v) for k,v in q.items()}
    nf = {k:normal_forms(v,N) for k,v in q.items()}
    for k, labels in nf.items():
        check_example_classes(k,labels,N)
    d,rows = {}, {}
    for x,y in product(q,repeat=2):
        r = compare(q[x],q[y],data[x],data[y])
        d[x,y] = r["degree"]
        values = ambiguity_sequence(nf[x],nf[y],N)
        if r["free"] and max(values)!=1:
            raise ArithmeticError("free migration failed")
        rows[x+"->"+y] = {**r, "ambiguity":values}
    for x,y,z in product(q,repeat=3):
        if d[x,z] > d[x,y]+d[y,z]:
            raise ArithmeticError("triangle")
        for i in range(N+1):
            get = lambda a,b: rows[a+"->"+b]["ambiguity"][i]
            if get(x,z)>get(x,y)*get(y,z):
                raise ArithmeticError("finite composition")
    def demand(ok):
        if not ok:
            raise ArithmeticError("analytical example failed")
    demand(d["gate1","gate2"]==1 and rows["gate1->gate2"]["unshifted_only"]==0)
    demand(d["gate2","gate1"]==0 and rows["gate2->gate1"]["free"])
    demand(d["sum","difference"]==1 and d["blank","both"]==2)
    demand(d["blank","parity"]==0 and not rows["blank->parity"]["free"])
    demand(rows["blank->parity"]["ambiguity"] == [1]+[2]*N)
    demand(rows["blank->both"]["ambiguity"] == [(i+1)*(i+2)//2 for i in range(N+1)])
    demand(all(rows["both->"+k]["free"] for k in q))
    demand(all(d[x,x]==0 and rows[x+"->"+x]["free"] for x in q))
    demand(rows["equal->difference"]["free"] and rows["difference->equal"]["free"])
    return dict(examples=EXAMPLES,prefix_bound=N,ordered_pairs=len(rows),triangles=len(q)**3,
                checked_independent_classes=sum(map(len,nf.values())),
                finite_triangle_checks=len(q)**3*(N+1), results=rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("old",nargs="?")
    p.add_argument("new",nargs="?")
    args=p.parse_args()
    if (args.old is None)!=(args.new is None):
        p.error("provide two query graphs or no arguments")
    if args.old is None:
        data = suite()
    else:
        old, new = Query(args.old), Query(args.new)
        a,b = extract(old),extract(new)
        data = dict(**compare(old,new,a,b),source_moves=a,target_moves=b)
    print(json.dumps(data,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
