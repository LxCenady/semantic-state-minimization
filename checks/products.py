"""Checks for partial matrices as inputs to stream summary synthesis."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import json

from ranks import Menu, basis, bits, family, restrict


def product_table(M,N,absorb):
    def mul(a,b):
        if a is not None and b is not None:
            return a*b
        if absorb and (a==0 or b==0):
            return 0
        return None
    return [[mul(a,b) for a in u for b in v] for u in M for v in N]


def partial_rows(M):
    for row in M:
        yield sum(1<<j for j,a in enumerate(row) if a is not None),tuple(
            t if t is not None else 0 for t in row)


def rank(M):
    return len(basis(M,len(M[0]))) if M else 0


def q(M):
    """Enumerate intersections of known domains, not all subsets of cells."""
    n = len(M[0])
    rows = list(partial_rows(M))
    best = 0
    for C in family(n,[m for m,_ in rows]):
        if C.bit_count()<=best:
            continue
        keep = [tuple(v[j] for j in bits(C)) for m,v in rows if not C&~m]
        if len(keep)>best:
            best = max(best,rank(keep))
    return best


def completion(M,B):
    assert len(M)==len(B)
    assert all(x is None or x==y for v,w in zip(M,B,strict=True)
               for x,y in zip(v,w,strict=True))
    assert all(x is not None for w in B for x in w)
    return rank(B)


def embed(M):
    """Each row gets a private event, so every requested score can be exposed."""
    n = len(M[0])
    rows = [w for w in M if any(x for x in w if x is not None)]
    pivots = [next(j for j,x in enumerate(w) if x) for w in rows]
    A = [[0]*(n+len(rows))]
    for i,w in enumerate(rows):
        A.append(list(w)+[-w[pivots[i]] if i==l else None for l in range(len(rows))])
    return A,pivots


def extend(B,pivots):
    return [list(w)+[-w[j] for j in pivots] for w in B]


def recoverable(M,A):
    """Do the fixed rows in A span every prescription after restricting?"""
    for S,v in partial_rows(M):
        space = [restrict(tuple(a),S) for a in A]
        if rank(space+[v])>rank(space):
            return False
    return True


def embedding_audit():
    seed = 9301
    rng = Random(seed)
    cases = 0
    checks = 0
    def cases_iter():
        for p in product((None,0,1),repeat=6):
            yield [list(p[:3]),list(p[3:])]
        for _ in range(70):
            k = rng.randrange(2,5)
            n = rng.randrange(2,6)
            yield [[rng.choice((None,None,-1,Q(1,2),0,1,2)) for j in range(n)]
                   for i in range(k)]

    for M in cases_iter():
        menu,pivots = embed(M)
        A = Menu(menu)
        expected = q(M)
        for mode in ("value","choice","profile"):
            assert A.degree(mode)==expected
        for blank in (0,1,-1):
            B = [[x if x is not None else blank for x in w] for w in M]
            ext = extend(B,pivots)
            assert completion(M,B)==rank(ext)
            for mode in ("value","choice","profile"):
                for S,v in A.matrix(mode):
                    space = [restrict(w,S) for w in ext]
                    assert rank(space+[v])==rank(space)
                checks += 1
        cases += 1
    return dict(seed=seed, matrices=cases, mode_completion_checks=checks)


def priorities():
    results = []
    for n in range(1,10):
        M = [[int(i==j) if j//2<=i//2 else None for j in range(2*n)]
             for i in range(2*n)]
        menu = Menu(M)
        assert menu.degree("choice")==1
        assert menu.degree("value")==menu.degree("profile")==2
        # Fixed gap counters. A triangular minor makes them necessary.
        C = [[(1 if j%2==0 else -1)*int(i==j//2) for j in range(2*n)]
             for i in range(n)]
        assert all(rank([restrict(w,S) for w in C]+[v])==rank([restrict(w,S) for w in C])
                   for S,v in menu.matrix("choice"))
        results.append([n,1,n,2,2*n])
    return results


def cycle():
    B = [[1 if i==j else None if (j-i)%5 in (1,4) else 0 for j in range(5)]
         for i in range(5)]
    strict = product_table(B,B,False)
    zero = product_table(B,B,True)
    assert q(B)==2 and q(strict)==4 and q(zero)==5
    assert all(Menu(M).degree("profile")==r for M,r in ((B,2),(strict,4),(zero,5)))
    independent = [5*i+2*i%5 for i in range(5)]
    assert all(zero[i][j]==int(i==j) for i in independent for j in independent)
    # Complete by assigning every vertex to one clique of a cover.
    def cover_matrix(groups,n):
        color = [next(i for i,g in enumerate(groups) if v in g) for v in range(n)]
        return [[int(i==j) for j in color] for i in color]
    single = cover_matrix([{0,1},{2,3},{4}],5)
    assert completion(B,single)==3
    colors = [(i+2*j)%5 for i in range(5) for j in range(5)]
    strict_completion = [[int(i==j) for j in colors] for i in colors]
    assert completion(strict,strict_completion)==5
    # Two rows per outer index give prescribed I_2 inner blocks, while
    # outer nonneighbors still have all-zero two-by-two off-diagonal blocks.
    for i,j in product(range(5),repeat=2):
        if i==j or (i-j)%5 in (2,3):
            assert all(strict[5*i+a][5*j+b]==int(i==j and a==b)
                       for a,b in product((0,2),repeat=2))
    corners = [(0,0),(0,1),(4,3),(1,3),(1,0),(2,2),(3,4),(3,1)]
    blocks = [{5*((i+d)%5)+(j+e)%5 for d,e in product((0,1),repeat=2)}
              for i,j in corners]
    square = cover_matrix(blocks,25)
    assert completion(zero,square)==8
    # A local linear map produces B by subtracting consecutive rows.
    raw = []
    for v in B:
        raw.append([x+1 if x is not None else None for x in v])
        raw.append([1 if x is not None else None for x in v])
    assert [[x-y if x is not None and y is not None else None for x,y in zip(a,b)]
            for a,b in zip(raw[::2],raw[1::2])]==B
    assert q(raw)==2
    doubled = product_table(raw,raw,True)
    assert doubled==product_table(raw,raw,False) and q(doubled)==4
    return dict(single_q=2,single_completion=3,strict_square_q=4,strict_square_completion=5,
                absorbing_square_q=5,
                diagonal_indices=independent,absorbing_square_completion=8,
                cover_corners=corners,lifted_square_q=4)


def properties():
    rng = Random(7631)
    def sample():
        h,w = rng.randint(1,4),rng.randint(1,4)
        return [[rng.choice((None,None,0,0,-1,1,2)) for _ in range(w)] for _ in range(h)]
    strict = extra = 0
    for _ in range(140):
        A,B = sample(),sample()
        exact = q(A)*q(B)
        assert q(product_table(A,B,False))==exact
        richer = q(product_table(A,B,True))
        assert richer>=exact
        strict += 1
        extra += int(richer>exact)
        for off in (None,0):
            X = [u+[off]*len(B[0]) for u in A]+[[off]*len(A[0])+v for v in B]
            assert q(X)==(max(q(A),q(B)) if off is None else q(A)+q(B))
    return dict(seed=7631, paired_products=strict, strictly_larger=extra)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(embedding=embedding_audit(), priority=priorities(),
                          pentagon=cycle(), products=properties()),indent=2))
