"""Exact leading profiles for two time bounds. Only standard-library arithmetic.

All polynomials below are in ascending power order. An atomic term is a
d-tuple of rational slopes. A mixture stores positive rational weights.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import reduce
from math import comb, factorial, gcd, isqrt, lcm, prod


def trim(p):
    p = list(map(Q,p))
    while p and not p[-1]:
        p.pop()
    return p


def value(p,x):
    z = Q(0)
    for c in reversed(p):
        z = z*x+c
    return z


def rem(a,b):
    a = trim(a)
    while len(a)>=len(b):
        q = a[-1]/b[-1]
        j = len(a)-len(b)
        for i,c in enumerate(b):
            a[i+j] -= q*c
        a = trim(a)
    return a


def affine_change(p,a,b):
    """Coefficients of p(a + (b-a)x)."""
    return trim([sum(p[j]*comb(j,i)*a**(j-i)*(b-a)**i for j in range(i,len(p)))
                 for i in range(len(p))])


def has_root_inside(p):
    """Sturm test on (0,1), removing endpoint roots."""
    p = trim(p)
    assert p
    while not p[0]:
        p = p[1:]
    while not sum(p):
        q = []
        for a in p[:-1]:
            q.append(a+(q[-1] if q else 0))
        p = q
    chain = [p]
    if len(p)>1:
        chain.append([i*x for i,x in enumerate(p) if i])
        while r:=rem(chain[-2],chain[-1]):
            chain.append([-x for x in r])
    def changes(t):
        s = [a>0 for v in chain if (a:=value(v,Q(t)))!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return changes(0)!=changes(1)


def divisors(x):
    return {v for d in range(1,isqrt(abs(x))+1) if x%d==0 for v in (d,abs(x)//d)}


def rational_zeros(p,a,b):
    """Only positive roots are needed. Simple enumeration for small inputs."""
    while not p[0]:
        p = p[1:]
    D = lcm(*(x.denominator for x in p))
    ints = [int(x*D) for x in p]
    g = reduce(gcd,ints)
    candidates = {Q(r,s) for r in divisors(ints[0]//g)
                  for s in divisors(ints[-1]//g) if a<Q(r,s)<b}
    return sorted(x for x in candidates if not value(p,x))


def bernstein(p,n):
    # x^j = sum_{i>=j} (i choose j)/(n choose j) B_{i,n}(x).
    return [sum((p[j]*Q(comb(i,j),comb(n,j)) for j in range(min(i+1,len(p)))),
                Q(0)) for i in range(n+1)]


def checked(terms):
    if not terms or sum(terms.values())!=1:
        raise ValueError("total mass must be one")
    d = len(next(iter(terms)))
    if d<1 or any(len(s)!=d or min(s)<1 or w<=0 for s,w in terms.items()):
        raise ValueError("expected positive terms of a common dimension with slopes >= 1")
    return d


def from_density(d,atoms=(),pieces=(),*,finite=False):
    """Synthesize slopes from rational atoms and rational polynomial densities.

    Each piece (a,b,p) contributes p(x) on a<x<b. Each piece is checked on
    its own. Supply the density on disjoint open intervals for recognition.
    The caller specifies the dimension d. All arithmetic is exact.
    """
    if d<1:
        raise ValueError("positive dimension required")
    out = defaultdict(Q)
    for x,w in atoms:
        if Q(x)<1 or Q(w)<=0:
            raise ValueError("invalid atom")
        out[(Q(x),)*d] += Q(w)
    for a,b,p in pieces:
        a,b,p = Q(a),Q(b),trim(p)
        if not p:
            continue
        if a<1 or b<=a or len(p)>d-1:
            raise ValueError("invalid support or degree")
        knots = [a]+rational_zeros(p,a,b)+[b]
        stack = []
        for l,r in zip(knots,knots[1:]):
            if has_root_inside(affine_change(p,l,r)):
                raise ValueError("an irrational interior zero is impossible")
            if value(p,(l+r)/2)<=0:
                raise ValueError("density must be positive between its zeros")
            stack.append((l,r))
        while stack:
            l,r = stack.pop()
            coeff = bernstein(affine_change(p,l,r),d-2)
            if min(coeff)<0:
                mid = (l+r)/2
                stack.extend([(l,mid),(mid,r)])
                continue
            for j,c in enumerate(coeff):
                if c:
                    out[(l,)*(d-1-j)+(r,)*(j+1)] += (r-l)*c/(d-1)
    assert d==checked(out)
    if finite and any(min(s)==1 for s in out):
        raise ValueError("finite answers require support bounded away from one")
    return dict(sorted(out.items()))


def split(terms):
    """Split simplices along an edge at an interior knot, until at most two slopes."""
    checked(terms)
    out = defaultdict(Q)
    todo = [(tuple(sorted(map(Q,s))),Q(w)) for s,w in terms.items()]
    while todo:
        s,w = todo.pop()
        points = sorted(set(s))
        if len(points)<=2:
            out[s] += w
            continue
        a,c,b = points[0],points[1],points[-1]
        todo.append((tuple(sorted(s[:-1]+(c,))),w*(c-a)/(b-a)))
        todo.append((tuple(sorted(s[1:]+(c,))),w*(b-c)/(b-a)))
    checked(out)
    return dict(sorted(out.items()))


def beta_density(s):
    """Polynomial density of a uniform simplex projected onto two endpoint slopes."""
    d = len(s)
    a,b = sorted(set(s))
    i,j = s.count(b)-1,s.count(a)-1
    p = [Q(1)]
    for x,y in [(-a,1)]*i+[(b,-1)]*j:
        nxt = [Q(0)]*(len(p)+1)
        for k,z in enumerate(p):
            nxt[k] += z*x
            nxt[k+1] += z*y
        p = nxt
    return [Q(c)*(d-1)*comb(d-2,i)/(b-a)**(d-1) for c in p]


def integral(p,a,b,shift=0):
    return sum((v*(b**k-a**k)/k for i,v in enumerate(p) if (k:=i+1-shift)!=0),Q(0))


def profile(terms,s):
    """Limiting minimum by time floor(s*H), normalized by the uniform count U(H)."""
    d = checked(terms)
    s = Q(s)
    if s<0 or s>1:
        raise ValueError("expected 0 <= s <= 1")
    if not s:
        return Q(0)
    out = Q(0)
    for t,w in split(terms).items():
        a,b = t[0],t[-1]
        if a==b:
            out += w*min(s,1/a)**d
        else:
            p = beta_density(t)
            mid = min(b,max(a,1/s))
            out += w*(s**d*integral(p,a,mid)+integral(p,mid,b,d))
    return out


def raw_coefficient(s):
    d = len(s)
    if s[-1]==1:
        return Q(1,factorial(d))
    return Q(s[-1].numerator,factorial(d)*prod(x.denominator for x in s))


def branches(terms):
    """Choose integer multiplicities so that uniform leading weights match exactly."""
    checked(terms)
    weights = defaultdict(Q)
    for s,w in terms.items():
        weights[tuple(sorted(map(Q,s)))] += Q(w)
    ratios = {s:w/raw_coefficient(s) for s,w in weights.items()}
    mul = lcm(*(w.denominator for w in ratios.values()))
    counts = {s:int(mul*w) for s,w in ratios.items()}
    div = reduce(gcd,counts.values())
    return [(s,n//div) for s,n in sorted(counts.items())]


class Program:
    """Binary deterministic program with fixed translations and d registers.

    Controls carry zero, equality-test, selector or cycling readouts. The same
    table can be given directly to the symbolic compiler in affine.py.
    """
    def __init__(self,terms,*,max_branches=2048):
        d = self.d = checked(terms)
        self.copies = copies = branches(terms)
        count = sum(n for t,n in copies)
        if count>max_branches:
            raise ValueError("branch resource guard")
        self.slopes = [s for s,n in copies for _ in range(n)]
        self.width = (count-1).bit_length()
        self.uniform_lead = sum(raw_coefficient(s) for s in self.slopes)
        self.bounded_lead = sum(raw_coefficient(s)/prod(s) for s in self.slopes)
        self.tags = count
        desc = self.desc = []
        table = self.table = {}
        I = tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
        def state(kind=()):
            k = len(desc)
            desc.append(kind)
            table[k] = []
            return k
        def arc(u,b,v,i=-1,c=0):
            assert len(table[u])==b
            table[u].append((v,I,tuple(c if k==i else 0 for k in range(d))))
        # Control zero is the root. Prefix-free fixed-length selector.
        heads = [state() for _ in range(2**self.width-1)]
        roots = [state() for _ in self.slopes]
        dead = state()
        arc(dead,0,dead)
        arc(dead,1,dead)
        for h in heads:
            for b in (0,1):
                j = 2*h+1+b
                arc(h,b,j if j<len(heads)+count else dead)
        for j,(root,s) in enumerate(zip(roots,self.slopes)):
            z = s.count(1)
            if z==d:
                loop = [root]+[state() for _ in range(d-1)]
                for i,u in enumerate(loop):
                    desc[u] = ("cycle",i,j)
                    arc(u,0,u,i,1)
                    arc(u,1,loop[(i+1)%d])
                continue
            cur = root
            for i,x in enumerate(s):
                nxt = state()
                arc(cur,0,cur,i,max(1,x.numerator-x.denominator))
                arc(cur,1,nxt)
                cur = nxt
            for i in reversed(range(z,d)):
                nxt = state()
                arc(cur,0,cur,i,-s[i].denominator)
                arc(cur,1,nxt)
                cur = nxt
            # Distinct suffix 0^j 1 following the last drain separator.
            if count>1:
                for bit in [0]*j+[1]:
                    nxt = state()
                    arc(cur,0,nxt if bit==0 else dead)
                    arc(cur,1,nxt if bit==1 else dead)
                    cur = nxt
            for i in range(max(1,z)):
                desc[cur] = ("finish",z,i)
                nxt = state() if i+1<z else dead
                arc(cur,0,nxt)
                arc(cur,1,dead)
                cur = nxt
        assert all(len(edges)==2 for edges in table.values())

    def relation(self,p,x,y):
        desc = self.desc[p]
        if not desc:
            return y+"=0"
        kind,i,j = desc
        if kind=="cycle":
            return f"{y}={self.tags}*({x[i]})+{j+1}"
        eq = " and ".join("("+t+")=0" for t in x[i:])
        val = "("+x[j]+")+1" if i else "1"
        return f"(({eq}) and {y}={val}) or ((not ({eq})) and {y}=0)"

    def evaluate(self,word):
        p,x = 0,(0,)*self.d
        for bit in word:
            if bit not in "01":
                raise ValueError("binary input expected")
            p,_,b = self.table[p][int(bit)]
            x = tuple(t+y for t,y in zip(x,b))
        if not self.desc[p]:
            return 0
        kind,i,j = self.desc[p]
        if kind=="cycle":
            return self.tags*x[i]+j+1
        return 0 if any(x[i:]) else (x[j]+1 if i else 1)
