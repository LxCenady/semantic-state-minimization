"""Exact analysis of a finite menu of additive actions with permanent exclusions.

Rows of the table are actions. Columns are event types. A None entry disables
an action for the rest of a stream. All arithmetic below is rational.
The small reference implementation enumerates vertices for exposure tests.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm


def bits(mask):
    while mask:
        a = mask & -mask
        yield a.bit_length()-1
        mask ^= a


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def restrict(v,mask):
    return tuple(x if mask>>i & 1 else 0 for i,x in enumerate(v))


def integer_ray(x):
    scale = lcm(*(Q(t).denominator for t in x))
    z = tuple(int(t*scale) for t in x)
    common = gcd(*z) or 1
    return tuple(t//common for t in z)


def echelon(rows,n):
    """Rational elimination, including an optional augmented part after column n."""
    a = [list(map(Q,row)) for row in rows]
    pivots = []
    for col in range(n):
        i = len(pivots)
        p = next((j for j in range(i,len(a)) if a[j][col]),None)
        if p is None:
            continue
        a[i],a[p] = a[p],a[i]
        div = a[i][col]
        a[i] = [x/div for x in a[i]]
        for j in range(len(a)):
            if i!=j and (m:=a[j][col]):
                a[j] = [x-m*y for x,y in zip(a[j],a[i],strict=True)]
        pivots.append(col)
        if len(pivots)==len(a):
            break
    return a,pivots


def basis(rows,n):
    a,cols = echelon(rows,n)
    return tuple(integer_ray(v) for v in a[:len(cols)])


def coordinates(v,space):
    # basis() is in scaled reduced row echelon form.
    r = []
    w = v
    for t in space:
        i = next(j for j,x in enumerate(t) if x)
        c = Q(w[i],t[i])
        r.append(c)
        w = tuple(x-c*y for x,y in zip(w,t,strict=True))
    assert not any(w), (v,space,w)
    return tuple(r)


@lru_cache(None)
def expose_ray(constraints,dimension):
    """Given strict homogeneous inequalities plus positivity, find an integer point."""
    if not dimension:
        return () if not constraints else None
    positive = tuple(tuple(int(j==i) for i in range(dimension)) for j in range(dimension))
    constraints = tuple(sorted(set(constraints+positive)))
    if any(max(v)<=0 for v in constraints):
        return None
    ones = (1,)*dimension
    if all(dot(row,ones)>0 for row in constraints):
        return ones
    for i in range(dimension):
        trial = tuple(1+int(i==j) for j in range(dimension))
        if all(dot(row,trial)>0 for row in constraints):
            return trial
    # Scale all strict inequalities to >= 1. A nonempty region has a
    # vertex since the coordinate lower bounds rule out a line.
    for selected in combinations(constraints,dimension):
        a,p = echelon([v+(1,) for v in selected],dimension)
        if len(p)!=dimension:
            continue
        x = tuple(row[-1] for row in a)
        if all(dot(v,x)>0 for v in constraints):
            return integer_ray(x)
    return None


def family(n,masks):
    """All intersections, including the empty intersection = full universe."""
    out = {(1<<n)-1}
    for m in masks:
        out |= {c&m for c in out}
    return tuple(sorted(out))


class Menu:
    def __init__(self,A):
        assert A and A[0] and all(len(row)==len(A[0]) for row in A)
        self.n = len(A[0])
        self.all = (1<<self.n)-1
        self.zero = (0,)*self.n
        self.domain = tuple(sum(1<<i for i,t in enumerate(row) if t is not None)
                            for row in A)
        self.weights = tuple(tuple(Q(t) if t is not None else Q(0) for t in row) for row in A)
        self.closed = family(self.n,self.domain)
        self.rays = {}
        self.fast = {}
        self.matrices = {}

    def support(self,x):
        return sum(1<<i for i,t in enumerate(x) if t)

    def feasible(self,S):
        return tuple(j for j,D in enumerate(self.domain) if not S & ~D)

    def close(self,S):
        R = self.all
        for j in self.feasible(S):
            R &= self.domain[j]
        return R

    def optimal(self,x):
        values = {i:dot(self.weights[i],x) for i in self.feasible(self.support(x))}
        best = max(values.values(),default=None)
        return best,frozenset(j for j,b in values.items() if b==best)

    def exposed(self,S):
        """Each distinct exposed score -> (representative action, exposing input)."""
        if S in self.rays:
            return self.rays[S]
        forms = {}
        for j in self.feasible(S):
            forms.setdefault(restrict(self.weights[j],S),j)
        result = {}
        for v,j in forms.items():
            A = tuple(sorted(set(integer_ray(tuple(v[i]-w[i] for i in bits(S)))
                                 for w in forms if v!=w)))
            sol = expose_ray(A,S.bit_count())
            if sol is not None:
                x = [0]*self.n
                for i,c in zip(bits(S),sol,strict=True):
                    x[i] = c
                assert j in self.optimal(x)[1] and self.support(x)==S
                result[v] = j,tuple(x)
        assert result or not forms
        self.rays[S] = result
        return result

    def directions(self,S,mode):
        if mode=="profile":
            return tuple(restrict(self.weights[j],S) for j in self.feasible(S))
        E = tuple(self.exposed(S))
        if mode=="value":
            return E
        assert mode=="choice"
        return tuple(sub(v,E[0]) for v in E[1:])

    def extent_masks(self,mode):
        out = set(self.domain)
        if mode=="choice":
            out |= {a&b for a,b in combinations(self.domain,2)}
        return tuple(sorted(out))

    def matrix(self,mode):
        """Rows of the partially specified matrix, each with its domain of validity."""
        if mode not in self.matrices:
            self.matrices[mode] = tuple((S,v) for S in self.extent_masks(mode)
                                       for v in self.directions(S,mode) if any(v))
        return self.matrices[mode]

    def space(self,C,mode):
        if (C,mode) not in self.fast:
            # Cache the restricted rows obtained from only single and pair masks.
            self.fast[C,mode] = basis([restrict(v,C) for S,v in self.matrix(mode)
                                       if C & ~S == 0],self.n)
        return self.fast[C,mode]

    def exhaustive_space(self,C,mode):
        rows = [restrict(v,C) for S in range(self.all+1) if not C & ~S
                for v in self.directions(S,mode)]
        return basis(rows,self.n)

    def degree(self,mode):
        return max(len(self.space(C,mode)) for C in self.closed)

    def compile(self,mode):
        """Only transition and output tables survive in the returned machine."""
        kind = "choice" if mode=="winners" else mode
        # For all ties also track the actual support. A form may tie just
        # on a boundary of a closed support and still have to be reported.
        close = (lambda x:x) if mode=="winners" else self.close
        sets = range(self.all+1) if mode=="winners" else self.closed
        table = {}
        output = {}
        for C in sets:
            old = self.space(C,kind)
            for i in range(self.n):
                D = close(C | (1<<i))
                assert not C & ~D
                new = self.space(D,kind)
                table[C,i] = D,tuple((coordinates(restrict(v,C),old),v[i]) for v in new)
            if mode=="profile":
                output[C] = tuple((j,coordinates(restrict(self.weights[j],C),old))
                                  for j in self.feasible(C))
                continue
            out = self.exposed(C)
            anchor = next(iter(out),self.zero) if kind=="choice" else self.zero
            if mode=="winners":
                options = []
                for j in self.feasible(C):
                    diff = sub(restrict(self.weights[j],C),anchor)
                    # A difference outside this span cannot tie at any
                    # point with strictly positive counts on C.
                    if len(basis(old+(diff,),self.n))==len(old):
                        options.append((j,coordinates(diff,old)))
                output[C] = tuple(options)
                continue
            output[C] = tuple((j,coordinates(sub(v,anchor),old)) for v,(j,_) in out.items())
        start = close(0)
        return Machine(mode,(start,(0,)*len(self.space(start,kind))),table,output)

    def suffix(self,x,y,S,mode):
        """Find a common suffix separating 2x and 2y using a prescribed future support."""
        assert not (self.support(x)|self.support(y)) & ~S
        delta = sub(x,y)
        E = self.exposed(S)
        z = None
        if mode=="value":
            for v,(_,positive) in E.items():
                if dot(v,delta):
                    z = positive
                    break
        else:
            assert mode=="choice"
            # Move along the line between two strict regions. At a crossing
            # the optimum must contain two different directional slopes.
            for a,b in combinations(E,2):
                if dot(a,delta)==dot(b,delta):
                    continue
                u,v = E[a][1],E[b][1]
                for f,g in combinations(E,2):
                    d = sub(f,g)
                    t0,t1 = dot(d,u),dot(d,v)
                    if t0*t1 >= 0:
                        continue
                    t = Q(t0,t0-t1)
                    q = integer_ray(tuple((1-t)*l+t*r for l,r in zip(u,v,strict=True)))
                    _,actions = self.optimal(q)
                    if len({dot(self.weights[j],delta) for j in actions})>1:
                        z = q
                        break
                if z is not None:
                    break
        if z is None:
            return None
        best,_ = self.optimal(z)
        margins = [best-dot(self.weights[j],z) for j in self.feasible(S)]
        gap = min((g for g in margins if g>0),default=Q(1))
        shift = max(abs(dot(self.weights[j],delta)) for j in self.feasible(S))
        scale = 1+max(max(x)+max(y),int(2*shift/gap))
        suffix = tuple(scale*a-b-c for a,b,c in zip(z,x,y,strict=True))
        assert min(suffix)>=0
        left,right = [self.optimal(tuple(2*a+b for a,b in zip(p,suffix,strict=True)))
                      for p in (x,y)]
        if mode=="choice":
            assert left[1].isdisjoint(right[1])
        else:
            assert left[0]!=right[0]
        return suffix


class Machine:
    def __init__(self,mode,start,table,output):
        self.mode,self.start,self.table,self.output = mode,start,table,output

    def step(self,state,i):
        C,x = state
        D,transform = self.table[C,i]
        y = tuple(dot(a,x)+b for a,b in transform)
        assert all(Q(c).denominator==1 for c in y)
        return D,tuple(map(int,y))

    def read(self,state):
        S,x = state
        options = self.output[S]
        if self.mode=="profile":
            return {j:dot(w,x) for j,w in options}
        if self.mode=="winners":
            values = {j:dot(w,x) for j,w in options}
            best = max(values.values(),default=None)
            return frozenset(j for j,v in values.items() if v==best)
        if not options:
            return None
        score,j = max((dot(w,x),-j) for j,w in options)
        return score if self.mode=="value" else -j

    def consume(self,word):
        state = self.start
        for i in word:
            state = self.step(state,i)
        return state
