"""Construct & verify deterministic transducers with a full one-way source.

All initial worlds are possible. Each cell is a possible receiver state.
No additional protocol state is permitted. Exhaustive search is for small
inputs only. A failed computation never reports an optimum.
"""
from itertools import combinations, product
from fdsm import World, assisted, bits, fibres, lower, minimize, number
import argparse
import json


class Impossible(ValueError):
    pass


def row_cover(choices, cap):
    """Hit each label set by a common list of at most cap labels."""
    todo = sorted(set(choices), key=lambda v:(len(v), sorted(v)))
    def go(left, used):
        if not left:
            return used
        if len(used) >= cap:
            return None
        for label in sorted(left[0]):
            result = go([v for v in left if label not in v], used+(label,))
            if result is not None:
                return result
        return None
    return go(todo, ())


def migration(cells, old):
    """Minimize the number of initial messages for a prescribed cover."""
    tags = [set() for _ in old]
    for i,cell in enumerate(cells):
        for x in cell:
            tags[x].add(i)
    if not all(tags):
        raise Impossible('incomplete relation')
    rows={}
    for s,xs in enumerate(fibres(number(old))):
        possible={frozenset(tags[x]) for x in xs}
        if all(len(row)==1 for row in possible):
            rows[s]=tuple(sorted(set().union(*possible)))
        else:
            for cap in range(1,len(cells)+1):
                row=row_cover(possible,cap)
                if row is not None:
                    rows[s]=row
                    break
    return bits(max(map(len,rows.values()))),rows


def compile_cover(m, cells, b, view=None):
    """Optional view(s,a,x) is a prescribed legal deterministic transcript.
    Return row-wise encoder and decoder tables. In the default full view the
    transcript is x. Index lengths may be padded to b by public convention.
    """
    if type(b) != int or b < 0:
        raise ValueError('negative budget')
    cells = tuple(tuple(sorted(set(c))) for c in cells)
    cap = 1 << min(b, bits(len(m.names)))
    incidence = [set() for _ in m.names]
    out = []
    for s,cell in enumerate(cells):
        if not cell or any(x<0 or x>=len(incidence) for x in cell):
            raise Impossible('malformed or empty cell')
        if len({m.see[x] for x in cell})!=1:
            raise Impossible('cannot read locally')
        out.append(m.see[cell[0]])
        for x in cell:
            incidence[x].add(s)
    if not all(incidence):
        raise Impossible('initial world missing')
    e,d={},{}
    for s,cell in enumerate(cells):
        for a,col in m.move.items():
            possible={}
            for x in cell:
                t = x if view is None else view(s,a,x)
                labels = incidence[col[x]]
                possible[t] = labels & possible[t] if t in possible else labels
            if all(len(v)==1 for v in possible.values()):
                row = tuple(sorted(set.union(*possible.values())))
            else:
                row = row_cover([frozenset(v) for v in possible.values()],cap)
            if not row or len(row)>cap:
                raise Impossible('no legal transition on row')
            d[s,a]=row
            for t,p in possible.items():
                e[s,a,t]=next(i for i,y in enumerate(row) if y in p)
    return dict(cells=cells, read=tuple(out), start=tuple(min(v) for v in incidence),
                encode=e, decode=d)


def check(m,prog,b,view=None):
    """Independent universal one-step check, on all incidences including aliases."""
    cells=[set(c) for c in prog['cells']]
    if len(prog['start'])!=len(m.names):
        raise AssertionError('missing installation')
    for x,s in enumerate(prog['start']):
        assert 0<=s<len(cells) and x in cells[s]
    checks=0
    for s,cell in enumerate(cells):
        for x in cell:
            assert prog['read'][s]==m.see[x]
            for a,col in m.move.items():
                t=x if view is None else view(s,a,x)
                msg=prog['encode'][s,a,t]
                destinations=prog['decode'][s,a]
                assert 0<=msg<len(destinations) and bits(len(destinations))<=b
                y=destinations[msg]
                assert 0<=y<len(cells) and col[x] in cells[y]
                assert prog['read'][y]==m.see[col[x]]
                checks+=1
    return checks


def exact(m,b,limit=1_000_000):
    """Exhaust all homogeneous covers ordered by size. No fixed/alias assumption."""
    if limit<1:
        raise ValueError('choose a positive limit')
    groups=fibres(number(m.see))
    minimum=lower(m,list(m.move),b)
    # A partition is a cover. No minimum cover needs repeated cells.
    upper=minimize(m,list(m.move))[0]
    if minimum==len(upper):
        return compile_cover(m,upper.groups,b),0
    visited=0
    def visit():
        nonlocal visited
        visited+=1
        if visited>limit:
            raise RuntimeError('cover search limit reached, optimum unknown')
    def choices(g,k):
        if k==1:
            yield (g,)
            return
        if len(g)>16:
            raise RuntimeError('search supports up to 16 worlds per split class')
        candidates=[v for j in range(1,len(g)+1) for v in combinations(g,j)]
        for cs in combinations(candidates,k):
            visit()
            if len(set().union(*cs))==len(g):
                yield cs
    def build(index,count,cs):
        if index==len(groups):
            if count==0:
                visit()
                yield cs
            return
        g=groups[index]
        room=count-(len(groups)-index-1)
        for k in range(1,min(room,(1<<min(30,len(g)))-1)+1):
            for v in choices(g,k):
                yield from build(index+1,count-k,cs+v)
    for n in range(minimum,len(upper)):
        for cells in build(0,n,()):
            try:
                return compile_cover(m,cells,b),visited
            except Impossible:
                pass
    return compile_cover(m,upper.groups,b),visited


def family(q,L,h):
    """[L] × [q] × [q] alphabet, q+1 centers, q-1 dummies.
    Both orders for the first two letters. Remaining distinguished letters
    are assigned in lexicographic order, each to its own dummy.
    """
    if q<2 or q&(q-1) or L<1 or h<1:
        raise ValueError('use q=2^b >= 2, L>=1, h>=1')
    m=q*q*L
    from math import comb
    ops=2+q*m*(m-1)*comb(m-2,q-2)
    if h>24 or (m**h+2*q)*ops > 4_000_000:
        raise RuntimeError('too large to materialize, reduce parameters')
    words=list(product(range(m),repeat=h))
    idx={w:i for i,w in enumerate(words)}
    n=len(words)
    centers=list(range(n,n+q+1))
    dummy=list(range(n+q+1,n+2*q))
    fixed=tuple(centers+dummy)
    move={'rot':tuple(idx[w[1:]+w[:1]] for w in words)+fixed,
          'reveal':tuple(range(n))+(0,centers[0])+tuple(dummy)*2}
    for j in range(q):
        for u in range(m):
            for v in range(m):
                if u==v:
                    continue
                for extra in combinations([w for w in range(m) if w not in (u,v)],q-2):
                    row=[dummy[0]]*m
                    row[u],row[v]=centers[j],centers[j+1]
                    for w,d in zip(extra,dummy[1:]):
                        row[w]=d
                    move[f'test{j},{u},{v},{extra}']=tuple(row[w[0]] for w in words)+fixed
    assert len(move)==ops
    spec=World(tuple(map(str,range(n+2*q))),
               tuple(['R']*n+['C']*(q+1)+[f'd{i}' for i in range(q-1)]),move)
    fixed=fibres(number((tuple(i//(q*q) for i in w),w[0]//q%q) for w in words))
    common=((centers[0],),tuple(centers[1:]))+tuple((d,) for d in dummy)
    overlap=(tuple(range(n)),tuple(centers[:2]))+common[1:]
    return spec,fixed+common,overlap


def without_feedback(m,cover):
    """Independent binary decoder. No client state is supplied to the sender."""
    root,u,v,d=cover
    assert len(u)==2 and len(v)==2 and u[1]==v[0] and len(d)==1
    c0,c1=u
    c2=v[1]
    send={}
    recv={}
    for a,col in m.move.items():
        for s in range(4):
            recv[s,a]=(s,s)
        if a.startswith('test'):
            recv[0,a]=(1 if a.startswith('test0,') else 2,3)
        if a=='reveal':
            # c1 uses the same signal whichever alias was previously used.
            recv[1,a]=(0,1)
            recv[2,a]=(3,1)
        for x in range(len(m.names)):
            send[a,x]=int((a=='reveal' and x==c1) or
                          (a.startswith('test') and x<len(root) and col[x]==d[0]))
    assert c0==len(root) and c2==c0+2
    return check(m,dict(cells=cover,start=(0,)*len(root)+(1,1,2,3),read=('R','C','C','d0'),
            encode={(s,a,x):send[a,x] for s,C in enumerate(cover) for x in C for a in m.move},
            decode=recv),1)


def measure(q,L,h):
    w,partition,cover=family(q,L,h)
    b=bits(q)
    expected=(q*L**h+q+1,q+2)
    assert (len(partition),len(cover))==expected
    assert len(minimize(w,list(w.move))[0])==len(w.names)
    checks=[check(w,compile_cover(w,cs,b),b) for cs in (partition,cover)]
    fees=[migration(cs,w.see)[0] for cs in (partition,cover)]
    assert fees==[bits(q*L**h),1]
    assert sum(map(len,cover))==len(w.names)+1
    result=dict(q=q,L=L,h=h,worlds=len(w.names),actions=len(w.move),
                constructed_states=expected,migration_bits=fees,incidence_actions_checked=checks)
    if q==2:
        assert without_feedback(w,cover)==checks[1]
        result['verified_without_receiver_feedback']=True
    if q==2 and L<=2 and h==1:
        z,_,_=assisted(w,list(w.move),b)
        exact_cover,visits=exact(w,b)
        check(w,exact_cover,b)
        assert (len(z),len(exact_cover['cells']))==expected
        result.update(independent_optima=expected,cover_nodes=visits)
    return result


def experiment():
    import ring
    w=ring.cycle("AABABACBB")
    p,n=exact(w,1)
    check(w,p,1)
    m,_,overlap=family(2,2,1)
    def hidden(s,a,x):
        return m.see[x]
    try:
        compile_cover(m,overlap,20,hidden)
        raise AssertionError('hidden source incorrectly reported feasible')
    except Impossible:
        pass
    return dict(family=[measure(2,2,h) for h in range(1,5)]+[measure(2,1,1)],
                ring=dict(history_states=len(p['cells']),visits=n),
                same_cells_source_sees_only_current_symbol='infeasible even with unbounded reply')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case',nargs=3,metavar=('Q','L','H'),type=int)
    args=parser.parse_args()
    print(json.dumps(measure(*args.case) if args.case else experiment(),indent=2))
