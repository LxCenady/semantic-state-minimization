"""Rational tests of the one-extra-coordinate theorem and dimension examples."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations,permutations
from math import prod,gcd
from random import Random
import json

from amplify import cycle_lift
from powers import simple_cycle as ring
from products import rank
from periods import one_extra,signed_incidence,normalize,frame,price,distances,arcs
from ranks import dot


def replay(mats,plan):
    """Check every required scalar in every block of the strict product."""
    columns = []
    for A in mats:
        columns.append(tuple((r,c,a) for r,row in enumerate(A)
                             for c,a in enumerate(row) if a is not None))
    rows,cols = {},{}
    entries = 0
    for known in product(*columns):
        r,c,values = zip(*known)
        if r not in rows:
            rows[r] = plan.row(r)
        if c not in cols:
            cols[c] = plan.column(c)
        expected = prod(values)
        for i,j in product(range(plan.d),repeat=2):
            assert dot(rows[r][i],cols[c][j])==(expected if i==j else 0)
            entries += 1
    return entries


def change(A,rng):
    scale = lambda:Q(rng.choice((-3,-1,1,2,5)),rng.randint(1,7))
    y = [scale() for _ in A[0]]
    result = []
    for row in A:
        x = scale()
        result.append([None if a is None else a*x*v for a,v in zip(row,y,strict=True)])
    rng.shuffle(result)
    indices = list(range(len(y)))
    rng.shuffle(indices)
    return [[r[j] for j in indices] for r in result]


def cycles(rng):
    cases = yes = replayed = 0
    for d in range(1,4):
        for a,b in product(range(3,11),repeat=2):
            for u,v in [(1,1),(1,2),(2,-3),(4,2)]:
                base = rng.choice((Q(2),Q(5,7),Q(-3,4)))
                mats = [change(ring(a,base**u),rng),change(ring(b,base**v),rng)]
                plan = one_extra(mats,d)
                want = (Q(abs(u),a)+Q(abs(v),b))/gcd(u,v)<=Q(1,d+1)
                assert bool(plan)==want
                cases += 1
                if plan:
                    yes += 1
                    replayed += replay(mats,plan)
            signed = [ring(a,-1),ring(b,-1)]
            assert bool(one_extra(signed,d))==(Q(1,a)+Q(1,b)<=Q(1,d+1))
            assert not one_extra([ring(a,2),ring(b,3)],d)
            cases += 2
    # Each right-hand gain separately looks like a multiple of the left
    # generator. Both loops on the left force the simultaneous choice.
    def bouquet(seq):
        n = 1+sum(k-1 for k,_ in seq)
        M = [[None]*(n+len(seq)-1) for _ in range(n)]
        i,j = 1,0
        for k,b in seq:
            A = ring(k,b)
            for a,row in enumerate(A):
                for v,x in enumerate(row):
                    M[0 if a==0 else i+a-1][j+v] = x
            i += k-1
            j += k
        return M
    first = bouquet([(6,4),(20,2)])
    second = ring(8,4)
    assert one_extra([ring(6,4),second]) and one_extra([ring(20,2),second])
    assert not one_extra([first,second])
    mixed = [change(bouquet([(10,4),(12,2)]),rng),change(second,rng),
             [[2,4],[3,6]]]
    p = one_extra(mixed)
    assert p and sum(t.cost for t in p.heights)==Q(9,20)
    replayed += replay(mixed,p)
    for d,b,t in product(range(1,6),(Q(2),Q(-1),Q(1,3)),range(-9,10)):
        V = frame(d,b,t,1)
        for h in (t,t+1):
            U = frame(d,b,h,0)
            assert all(dot(a,v)==(i==j) for i,a in enumerate(U) for j,v in enumerate(V))
    return dict(two_cycles=cases,positive_or_signed_power_completions=yes,
                specified_scalars=replayed,global_generator_counterexample=True)


def graph_possible(n,edges,bound,separation=1):
    # Independent graph homomorphism enumeration, fixing the first vertex at zero.
    neighbors = [[] for _ in range(n)]
    for i,j in edges:
        neighbors[j].append(i)
    used = [0]
    def visit(v):
        if v==n:
            return True
        for t in range(bound):
            if all(separation<=abs(t-used[i])<=bound-separation for i in neighbors[v]):
                used.append(t)
                if visit(v+1):
                    return True
                used.pop()
        return False
    return visit(1)


def graphs():
    counts = Counter()
    scalars = 0
    for n in range(3,6):
        possible = tuple(combinations(range(n),2))
        for r in range(n,len(possible)+1):
            for edges in combinations(possible,r):
                M = signed_incidence(n,edges)
                try:
                    t = normalize(M)
                except ValueError:
                    continue
                if all(x==1 for x in t.labels.values()):
                    assert graph_possible(n,edges,2)
                    continue
                mats = [M,ring(6,-1)]
                p = one_extra(mats)
                assert bool(p)==graph_possible(n,edges,3)
                counts["three" if p else "more"] += 1
                if p:
                    scalars += replay(mats,p)
                if n<=4 or len(edges)==n:
                    for d in (1,2,3):
                        D = d+1
                        pair = [M,ring(2*D,-1)]
                        q = one_extra(pair,d)
                        want = graph_possible(n,edges,4*D,2*D-1)
                        assert bool(q)==want
                        counts["circle_yes" if q else "circle_no"] += 1
                        if q:
                            scalars += replay(pair,q)
    assert all(counts.values())
    return dict(counts=dict(sorted(counts.items())),specified_scalars=scalars)


def means(rng):
    probes = 0
    for n in range(2,7):
        for _ in range(40):
            m = rng.randrange(2,6)
            k = {(r,c):rng.randint(-2,2) for r in range(n) for c in range(m)
                 if rng.randrange(2)}
            for j in range(m):
                k.setdefault((rng.randrange(n),j),rng.randint(0,1))
            edges = arcs(k,m)
            diff = {}
            for i,j,a in edges:
                diff[i,j] = min(a,diff.get((i,j),a))
            cost = Q(0)
            for l in range(2,n+1):
                for path in permutations(range(n),l):
                    if min(path)!=path[0]:
                        continue
                    pairs = list(zip(path,path[1:]+path[:1]))
                    if all(e in diff for e in pairs):
                        cost = max(cost,-Q(sum(diff[e] for e in pairs),l))
            assert distances(n,edges,cost) is not None
            if cost:
                assert distances(n,edges,cost-Q(1,10000)) is None
            w = price(n,m,k,2)
            assert bool(w)==(cost<=Q(1,2))
            if w:
                assert w.cost==cost
            probes += 1
    return probes


def flags():
    """Look for full flags in the successive width-one construction."""
    samples = []
    for qs,d in [((3,4),1),((4,4),2),((3,4,5),1),((4,5,6),2)]:
        n = len(qs)
        r = d+n
        seq = [cycle_lift(q,b,d+i) for i,(q,b) in enumerate(zip(qs,(2,3,5)))]
        def factor(x,side):
            basis = [tuple(int(i==j) for j in range(d)) for i in range(d)]
            for z,ab in zip(x,seq):
                transform = ab[side][z]
                basis = [tuple(dot(v,w) for w in zip(*transform)) for v in basis]
            return basis
        points = list(product(*(range(q) for q in qs)))
        rows = {x:factor(x,0) for x in points}
        cols = {x:factor(x,1) for x in points}
        count = 0
        first = None
        for y in points:
            images = {}
            for eps in product((0,1),repeat=n):
                x = tuple((v+e)%q for v,e,q in zip(y,eps,qs))
                a = prod(b for v,e,q,b in zip(y,eps,qs,(2,3,5)) if v+e==q)
                for i,j in product(range(d),repeat=2):
                    assert dot(rows[x][i],cols[y][j])==(a if i==j else 0)
                    count += 1
                images[eps] = rows[x]
            if first is None:
                def dimension(mask):
                    return rank([v for key,vs in images.items()
                                 if all(t==2 or t==u for t,u in zip(mask,key)) for v in vs])
                dims = {mask:dimension(mask) for mask in product(range(3),repeat=n)}
                for start,order in product(images,permutations(range(n))):
                    current = list(start)
                    path = [d]
                    for i in order:
                        current[i] = 2
                        path.append(dims[tuple(current)])
                    if path==list(range(d,r+1)):
                        first = [y,start,order,path]
                        break
        assert first is not None
        samples.append(dict(q=qs,d=d,width=r,entries=count,flag=first))
    return samples


if __name__=="__main__":
    assert __debug__
    rng = Random(32590)
    print(json.dumps(dict(seed=32590,cycles=cycles(rng),graphs=graphs(),
                          exact_cycle_means=means(rng),full_flags=flags()),indent=2))
