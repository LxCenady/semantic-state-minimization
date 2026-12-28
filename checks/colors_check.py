"""Independent finite probes for the diagonal coloring and chain arguments."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb,factorial
from random import Random
import json

from diagonal import binary_core,excess,partial_valid


def event(part,red):
    """First two cells are designated large. Other cells are reproducible."""
    a,b,*small = part
    return ((a<=red and b.isdisjoint(red)) or
            (b<=red and a.isdisjoint(red))) and all(
                t<=red or t.isdisjoint(red) for t in small)


def mix(p,ci,cj,x,y):
    assert x<=y and event(ci,x) and event(cj,y) and excess(ci)==excess(cj)==p
    def sides(part,red):
        return ([c for c in part if c<=red],[c for c in part if c.isdisjoint(red)])
    a,b = sides(ci,x)
    c,e = sides(cj,y)
    new = y-x
    delta = excess(c)-excess(a)
    if delta>=len(new):
        return "reverse",b,c
    return ("forward" if not new else "third"),a,e


def replay(p,ci,cj,x,y,extra=None,flexible=False):
    """Build real replacement columns and check their union without counting colors."""
    mode,i_side,j_side = mix(p,ci,cj,x,y)
    parts = [ci,cj]
    # At most one designated large cell from either source column.
    chosen = [(0,i_side[0]),(1,j_side[0])]
    if mode=="third":
        assert extra and (y-x)<=extra and len(extra)>=2
        chosen.append((len(parts),extra))
        parts.append((extra,))
    originals = list(ci)+list(cj)+([extra] if extra else [])
    avoid = set().union(*originals)
    base = max(avoid)+1
    copies = switches = 0
    for t in i_side[1:]+j_side[1:]:
        if flexible:
            # A small cell can lose its last point, even when that point
            # is also present in one of the other selected cells.
            core = t-{max(t)}
            tips = sorted(avoid-core)+list(range(base,base+12*p))
            tips = tips[:12*p]
            partids = []
            for u in tips:
                partids.append(len(parts))
                parts.append((core|{u},))
            picked = next(z for z,u in zip(partids,tips) if u not in avoid)
            avoid.update(parts[picked][0])
            chosen.append((picked,parts[picked][0]))
            switches += 1
        else:
            chosen.append((len(parts),t))
            parts.append((t,))
            copies += 1
    assert partial_valid(parts,p,chosen)
    return mode,copies,switches


def random_column(rng,p,left,right):
    # Two designated opposite cells. Additional pairs draw from either side.
    t = rng.randint(0,p-2)
    s = rng.randint(1,p-t-1)
    sizes = [s+1,p-t-s+1]+[2]*t
    colors = [0,1]+[rng.randrange(2) for _ in range(t)]
    lists = [list(left),list(right)]
    for group in lists:
        rng.shuffle(group)
    return tuple(frozenset(lists[c].pop() for _ in range(d)) for d,c in zip(sizes,colors))


def exchanges(rng):
    modes = Counter()
    for p in range(2,10):
        for d in range(p+1):
            for _ in range(60):
                ids = list(range(4*p+d))
                rng.shuffle(ids)
                x,y = frozenset(ids[:2*p]),frozenset(ids[:2*p+d])
                universe = frozenset(ids)
                ci = random_column(rng,p,sorted(x),sorted(universe-x))
                cj = random_column(rng,p,sorted(y),sorted(universe-y))
                extra = (y-x)|{ids[0]}
                for flexible in (False,True):
                    mode,copies,switches = replay(p,ci,cj,x,y,extra,flexible)
                    modes[mode] += 1
                    modes["exact_copies"] += copies
                    modes["fresh_tips"] += switches
    return dict(sorted(modes.items()))


def assignments(n):
    for s in range(n+1):
        for seq in combinations(range(n),s):
            yield frozenset(seq)


def near_miss():
    # Two possible comparable events. A third column really is needed.
    a,b,c,d = map(frozenset,[(3,4),(0,1,2),(0,1,3),(2,5)])
    ci,cj = (a,b),(c,d)
    x,y = a,a|c
    assert event(ci,x) and event(cj,y) and x<y
    assert all(len(u|v)-2<3 for u,v in product(ci,cj))
    assert replay(3,ci,cj,x,y,frozenset([0,1]))[0]=="third"
    # A small monochromatic cell can flip on the same chain.
    single = tuple(map(frozenset,[(0,1,2),(3,4),(5,6)]))
    assert event(single,single[0]) and event(single,single[0]|single[2])
    assert not event(single,single[0]|{5})
    return dict(two_columns_block=False,third_column_block=True,
                same_column_can_recur=True)


def all_two():
    """All ordered pairs of partitions of a fixed four- to eight-point set."""
    stats = Counter()
    for n in range(4,9):
        univ = frozenset(range(n))
        choices = []
        for a in assignments(n):
            if 2<=len(a)<=n-2:
                choices.append((a,univ-a))
        for ci,cj in product(choices,repeat=2):
            x,y = ci[0],cj[0]
            if not x<=y:
                continue
            # No auxiliary column needed here since the opposite sides cover all points.
            mode,_,_ = replay(n-2,ci,cj,x,y)
            assert mode=="reverse"
            stats["equal" if x==y else "strict"] += 1
    return dict(stats)


def chain_weights(n,family):
    """Count chains hitting each rank, using the last occurrence."""
    by_size = Counter(map(len,family))
    visits = sum(Q(m,comb(n,t)) for t,m in by_size.items())
    last = 0
    empty = frozenset()
    ways = {}
    for x in sorted(assignments(n),key=lambda t:-len(t)):
        later_free = 1 if len(x)==n else sum(
            ways[x|{u}] for u in range(n) if u not in x)
        if x in family:
            last += factorial(len(x))*later_free
            ways[x] = 0
        else:
            ways[x] = later_free
    assert last+ways[empty]==factorial(n)
    hit = Q(last,factorial(n))
    assert hit<=visits
    assert Q(len(family),2**n)<=visits*Q(comb(n,n//2),2**n)
    return visits,hit


def chains():
    table = []
    for p in range(2,12):
        m = comb(p+1,p//2)
        n,base = binary_core(m)
        assert n==p+2
        univ = frozenset(range(n))
        events = set(base)|{univ-b for b in base}
        assert len(events)==2*m
        visits,hit = chain_weights(n,events)
        assert visits==hit
        assert Q(len(events),1<<n)==Q(m,1<<(p+1))
        table.append([p,m,str(visits),str(hit)])
    repeated = tuple(map(frozenset,[(0,1,2),(3,4),(5,6)]))
    visits,hit = chain_weights(7,{s for s in assignments(7) if event(repeated,s)})
    assert hit<visits
    return dict(columns=["p","binary_capacity","expected_visits","hit_probability"],
                binary=table,repeat=[str(visits),str(hit)])


def shadow(hist,b,l):
    assert 1<=l<=b//4
    k = b//(4*l)
    # Fair-bit mass, z-biased mass at z=1/(2k), union of k samples.
    def mass(z):
        return sum(v*z**i*(1-z)**(b-i) for i,v in hist.items())
    z = Q(1,2*k)
    half = Q(sum(hist.values()),2**b)
    one = mass(z)
    joined = mass(1-(1-z)**k)
    assert half<=joined<=one**k
    tail = 1-sum(comb(b,i)*z**i*(1-z)**(b-i) for i in range(l))
    assert tail>=Q(1,6)
    assert (1-Q(hist[l],comb(b,l)))*tail<=1-one


def downsets(rng):
    exact = generated = inequalities = 0
    n = 4
    for mask in range(1<<16):
        family = [x for x in range(16) if mask>>x&1]
        if all(mask>>(x^(1<<j))&1 for x in family for j in range(n) if x>>j&1):
            shadow(Counter(x.bit_count() for x in family),n,1)
            exact += 1
            inequalities += 1
    assert exact==168
    for n in range(5,21):
        for _ in range(12):
            family = set()
            for _ in range(15):
                x = rng.getrandbits(n)
                v = x
                while v:
                    family.add(v)
                    v = (v-1)&x
            family.add(0)
            hist = Counter(x.bit_count() for x in family)
            for l in range(1,n//4+1):
                shadow(hist,n,l)
                inequalities += 1
            generated += 1
    return dict(all_on_four=exact,random=generated,layer_checks=inequalities)


if __name__=="__main__":
    assert __debug__
    rng = Random(19793)
    print(json.dumps(dict(seed=19793,near_miss=near_miss(),all_two=all_two(),
                          exchanges=exchanges(rng),chain_counts=chains(),
                          downsets=downsets(rng)),indent=2))
