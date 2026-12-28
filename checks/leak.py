"""Exact reference routines for bounded-input leaky memory. Rational arithmetic."""
from fractions import Fraction as Q
from math import ceil


def required(eta,eps):
    assert 0<eta<=1 and eps>0
    return 1+max(0,ceil((1-2*eps)/(2*eta*eps)))


def error(eta,n):
    assert 0<eta<=1 and n>=1
    return Q(1)/(2*(1+eta*(n-1)))


def lattice(eta,eps):
    n = required(eta,eps)
    if n==1:
        return (Q(1,2),)
    return tuple(eps+(1-2*eps)*i/(n-1) for i in range(n))


def nearest(z,grid):
    if len(grid)==1:
        return 0
    return max(0,min(len(grid)-1,round((z-grid[0])/(grid[1]-grid[0]))))


def grid_step(i,a,eta,grid):
    return nearest((1-eta)*grid[i]+eta*a,grid)


def cover(segments):
    """Test if the closed intervals cover the entire unit interval."""
    top = Q(0)
    for l,r in sorted(segments):
        if l>top:
            return False
        top = max(top,r)
        if top>=1:
            return True
    return False


def is_invariant(cells,eta,eps):
    """Can *some* transition rule keep these enclosures for all real inputs?"""
    alpha = 1-eta
    if not any(l==0 for l,r in cells):
        return False
    for a,b in cells:
        if not 0<=a<=b<=1 or b-a>2*eps:
            return False
        # For each target compute all controls sending this whole cell inside it.
        if not cover(((l-alpha*a)/eta,(r-alpha*b)/eta) for l,r in cells):
            return False
    return True


def digital_bound(eta,eps,mesh):
    """Input alphabet includes both ends, largest gap is mesh."""
    assert 0<mesh<=1 and 0<eta<=1
    if eps>=Q(1,2):
        return 1
    return max(2,1+ceil((1-2*eps)/(2*eta*(eps+mesh/2))))


def machines(n,b):
    """Reachable tables in order of first discovery. State 0 is initial."""
    row = [0]*(n*b)
    def dfs(i,seen):
        if i==seen*b:
            if seen==n:
                yield tuple(row)
            return
        for j in range(min(n,seen+1)):
            row[i] = j
            yield from dfs(i+1,max(seen,j+1))
    yield from dfs(0,1)


def reverse_paths(delta,b):
    """All simple backward paths ending at the start or closing a cycle."""
    n = len(delta)//b
    back = [[] for _ in range(n)]
    for i,j in enumerate(delta):
        back[j].append(divmod(i,b))
    def visit(s,path,letters):
        if s==0:
            yield letters,None
        for p,a in back[s]:
            if p in path:
                yield letters+(a,),path.index(p)
            else:
                yield from visit(p,path+(p,),letters+(a,))
    return [tuple(visit(i,(i,),())) for i in range(n)]


def address_value(eta,inputs,letters,loop):
    """letters are ordered from newest to oldest."""
    alpha = 1-eta
    z = Q(0)
    if loop is not None:
        for i in reversed(letters[loop:]):
            z = alpha*z+eta*inputs[i]
        z /= 1-alpha**(len(letters)-loop)
        letters = letters[:loop]
    for i in reversed(letters):
        z = alpha*z+eta*inputs[i]
    return z


def evaluate_machine(delta,eta,inputs):
    """Exact closed reachable intervals by discounted backward paths."""
    b = len(inputs)
    lo,hi = [],[]
    for paths in reverse_paths(delta,b):
        vals = [address_value(eta,inputs,*p) for p in paths]
        lo.append(min(vals))
        hi.append(max(vals))
    assert lo[0]==0
    # Independently certify both fixed point equations.
    S = [[] for _ in lo]
    S[0].append((Q(0),Q(0)))
    for i,j in enumerate(delta):
        k,a = divmod(i,b)
        x = eta*inputs[a]
        S[j].append(((1-eta)*lo[k]+x,(1-eta)*hi[k]+x))
    for l,h,row in zip(lo,hi,S,strict=True):
        assert min(y[0] for y in row)==l and max(y[1] for y in row)==h
    return max((h-l)/2 for l,h in zip(lo,hi,strict=True))


def minimax(eta,n,b):
    inputs = [Q(k,b-1) for k in range(b)]
    best = Q(1)
    count = 0
    for table in machines(n,b):
        count += 1
        e = evaluate_machine(table,eta,inputs)
        if e<best:
            best,example = e,table
    return best,example,count
