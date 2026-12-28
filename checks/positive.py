"""Preserve rank-two feasibility using only positive 1,2 observations.

Tables are sparse maps (row,column) -> scalar. The factor conventions
here are a row vector and a column vector, both stored as tuples.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product

from ranks import dot


def check(A,solution,d=2):
    rows,cols = solution
    assert all(len(u)==d for u in rows.values()) and all(len(v)==d for v in cols.values())
    for (i,j),a in A.items():
        assert dot(rows[i],cols[j])==a
    return True


def transpose(B):
    return tuple(zip(*B,strict=True))


def mul(B,C):
    t = transpose(C)
    return tuple(tuple(dot(u,v) for v in t) for u in B)


def inv(B):
    (a,b),(c,d) = B
    k = Q(a*d-b*c)
    assert k
    return ((d/k,-b/k),(-c/k,a/k))


def mv(B,x):
    return tuple(dot(u,x) for u in B)


def basis(x,y):
    # First column y, with x*basis equal to either (0,1) or (x*y,0).
    a,b = x
    assert (a or b) and any(y)
    w = (b,-a) if dot(x,y) else ((1/Q(a),0) if a else (0,1/Q(b)))
    return transpose((y,w))


def complete_pair(B,r,c,x,y):
    """Extend any nonzero endpoints of the forced pairing."""
    v = mv(inv(B),c)
    assert dot(r,v)==dot(x,y)
    L = mul(basis(x,y),inv(basis(r,v)))
    U = mul(B,inv(L))
    assert mul(U,L)==B
    assert mv(transpose(L),x)==r and mv(U,y)==c
    return U,transpose(L)


OUTER = (((1,1),(1,2)),(2,1),(Q(2,3),2))
INNER = (((1,2),(2,1)),(1,1),(1,1))


def erase(A,solution=None):
    """A must be nonempty and binary, with no purely zero endpoints."""
    assert A and set(A.values())<={0,1}
    ri = {i for i,j in A}
    ci = {j for i,j in A}
    assert ri=={i for (i,j),v in A.items() if v}
    assert ci=={j for (i,j),v in A.items() if v}
    B = {e:x for e,x in A.items() if x}
    r0,c0 = max(ri)+1,max(ci)+1
    if solution is not None:
        check(A,solution)
        R,C = (dict(part) for part in solution)
    for (i,j),v in A.items():
        if v:
            continue
        for step,(core,x,y) in enumerate((OUTER,INNER)):
            for u,w in product(range(2),repeat=2):
                B[r0+u,c0+w] = core[u][w]
            for u in range(2):
                B[i,c0+u] = x[u]
                if step or u:
                    B[r0+u,j] = y[u]
            if solution is not None:
                rows,cols = complete_pair(core,x,y,R[i],C[j])
                for u in range(2):
                    R[r0+u],C[c0+u] = rows[u],cols[u]
            i = r0
            r0,c0 = r0+2,c0+2
    assert set(B.values())<={1,2} and len(B)==len(A)+14*sum(a==0 for a in A.values())
    if solution is None:
        return B
    check(B,(R,C))
    return B,(R,C)


def wrap(m):
    """A 4 by 4m torus, with 2m equal ports indexed by even diagonal times."""
    assert m>=1
    A,rows,cols = {},{},{}
    w = 4*m
    for a,b in product(range(4),range(w)):
        j = a*w+b
        band = (a+b)%4
        rows[j] = (1,0) if band<2 else (0,1)
        cols[j] = (1,1) if band<2 else (2,1)
        for p,q in product((0,1),repeat=2):
            i = (a+p)%4*w+(b+q)%w
            A[i,j] = 2 if band+p+q>=4 else 1
    ports = tuple(t%4*w+t for t in range(0,w,2))
    assert len(A)==64*m and len(ports)==2*m
    assert all(rows[i]==(1,0) for i in ports)
    return A,rows,cols,ports


def remap(rows,cols,x):
    """Apply a basis change making each row port equal to x."""
    assert any(x)
    U = (x,(0,1) if x[0] else (1,0))
    V = inv(U)
    return ({i:mv(transpose(U),z) for i,z in rows.items()},
            {j:mv(V,z) for j,z in cols.items()})


def copies(B,solution=None):
    """A disjoint torus per row and per column. Every external edge uses fresh ports.

    Return the sparse table, correspondence, and either a width-two
    extension of a supplied solution or an unconditional width-three witness.
    """
    assert B and set(B.values())<={1,2}
    if solution is not None:
        check(B,solution)
    A,R,C = {},{},{}
    ports = [{},{}]
    external = [{},{}]
    start = 0
    for side in (0,1):
        inc = defaultdict(list)
        for edge in B:
            inc[edge[side]].append(edge)
        for label,edges in inc.items():
            m = (len(edges)+1)//2
            T,U,V,places = wrap(m)
            if solution is not None:
                U,V = remap(U,V,solution[side][label])
            else:
                # One free row coordinate at each port. The private
                # columns ignore it. Reverse roles in a column gadget.
                U = {i:row+(1,) for i,row in U.items()}
                V = {j:col+(0,) for j,col in V.items()}
            if side:
                U,V = V,U
            R.update((start+i,z) for i,z in U.items())
            C.update((start+j,z) for j,z in V.items())
            for (i,j),a in T.items():
                u,v = (j,i) if side else (i,j)
                A[start+u,start+v] = a
            fresh = tuple(start+p for p in places)
            ports[side][label] = fresh
            for e,p in zip(edges,fresh):
                external[side][e] = p
            start += 16*m
    for e,a in B.items():
        i,j = external[0][e],external[1][e]
        assert (i,j) not in A
        A[i,j] = a
        if solution is None:
            assert C[j][-1]==1
            R[i] = R[i][:2]+(a-dot(R[i][:2],C[j][:2]),)
    check(A,(R,C),2 if solution is not None else 3)
    return A,ports,(R,C)


def project(B,ports,solution):
    ans = []
    for side in range(2):
        factors = {}
        for label,locations in ports[side].items():
            vals = {solution[side][k] for k in locations}
            assert len(vals)==1
            factors[label] = vals.pop()
        ans.append(factors)
    check(B,ans)
    return tuple(ans)


def inspect(A):
    """Check all rectangles via all pairs of rows with common columns."""
    assert A and set(A.values())<={1,2}
    cols = defaultdict(list)
    for (i,j),a in A.items():
        cols[j].append((i,a))
    seen = {}
    squares = 0
    for col in cols.values():
        for i,a in col:
            for j,b in col:
                if i>=j:
                    continue
                v,k = seen.get((i,j),((a,b),0))
                assert v[0]*b==v[1]*a
                squares += k
                seen[i,j] = (v,k+1)
    degree = [max(Counter(e[s] for e in A).values()) for s in (0,1)]
    assert max(degree)<=5
    return dict(rows=len(set(i for i,j in A)),columns=len(cols),entries=len(A),
                degree=degree,balanced_rectangles_2x2=squares)


def translate(A,solution=None):
    """Allow purely zero endpoints by deleting them and padding with zero vectors."""
    assert set(A.values())<={0,1}
    if solution is not None:
        check(A,solution)
    rows,cols = ({e[s] for e,a in A.items() if a} for s in (0,1))
    active = {e:a for e,a in A.items() if e[0] in rows and e[1] in cols}
    if not active:
        active = {(0,0):1}
        if solution is not None:
            solution = ({0:(1,0)},{0:(1,0)})
    elif solution is not None:
        solution = ({i:solution[0][i] for i in rows},{j:solution[1][j] for j in cols})
    if solution is None:
        return copies(erase(active))
    B,plan = erase(active,solution)
    return copies(B,plan)
