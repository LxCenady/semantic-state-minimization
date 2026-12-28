"""A fixed linear update, binary runs, and exact state counts for a square example.

The test at the end of a run list is a conjunction of integer linear tests.
There are no arithmetic tests in the transition function.
"""
from math import isqrt
from fractions import Fraction as Q


def word(runs):
    return "".join("0"*n+"1" for n in runs)


def scan(text,blocks):
    """Simultaneous update (counts,ages) <- (counts+e,ages+counts)."""
    counts = [0]*blocks
    ages = [0]*blocks
    i = 0
    for bit in text:
        if i==blocks:
            return None
        for j,c in enumerate(counts):
            ages[j] += c
        if bit=="0":
            counts[i] += 1
        elif bit=="1":
            i += 1
        else:
            raise ValueError("binary alphabet required")
    if i!=blocks:
        return None
    return counts,ages


def square(text):
    z = scan(text,3)
    if z is None:
        return False
    (x,y,t),(a,b,_) = z
    return x==y and a-b-x==t


def product_value(counts,ages,i):
    """For four consecutive runs (x,y,x,x), this linear expression equals xy."""
    assert counts[i]==counts[i+2]==counts[i+3]
    return ages[i]-2*ages[i+2]+ages[i+3]-counts[i]


def powers_word(q,Qmax,s,payload):
    assert 2<=q<=Qmax and all(0<=x<=s for x in payload)
    aux = [x for k in range(2,Qmax+1) for x in (s,s**(k-1),s,s)]
    return [s**q,*payload,*payload,*aux,s**Qmax]


def powers_accept(text,p,q,Qmax):
    """A finite program for each choice of parameters, with p-1 payload runs."""
    assert p>q and 2<=q<=Qmax<=p
    d = p-1
    start = 1+2*d
    z = scan(text,start+4*(Qmax-1)+1)
    if z is None:
        return False
    c,m = z
    s = c[start]
    if c[1:1+d]!=c[1+d:start] or any(x>s for x in c[1:1+d]):
        return False
    prev = s
    first = None
    for j in range(2,Qmax+1):
        i = start+4*(j-2)
        if c[i:i+4]!=[s,prev,s,s]:
            return False
        prev = product_value(c,m,i)
        if j==q:
            first = prev
    return c[0]==first and c[-1]==prev


def parameters(alpha,beta):
    """Realize the rational pair 1 <= alpha <= beta with beta > 1."""
    from math import lcm
    a,b = Q(alpha),Q(beta)
    if not 1<=a<=b or b==1:
        raise ValueError("expected 1 <= alpha <= beta with beta > 1")
    p = 2*lcm(a.numerator,b.numerator)
    return p,int(p/b),int(p/a)


def square_bounded(H):
    """Exact optimum for the square language, valid for H >= 11."""
    if H<11:
        raise ValueError("short initial segment outside formula")
    k = isqrt(H-2)-1
    return k+1+(k+1)*(k+2)//2+k*k+1+2


def square_uniform(H):
    """Count all permanent residuals by first reach length at most H."""
    first = H+1
    second = sum(min(x,H-x-1)+1 for x in range(H))
    # In the third block a residual requests a fixed number of zeros then a one.
    # Both endpoints of these intervals increase weakly with x.
    third,high = 0,-1
    for x in range(H//2):
        lo = max(0,x*x-(H-2*x-2))
        hi = x*x
        third += hi-max(lo,high+1)+1
        high = hi
    return first+second+third+int(H>=3)+int(H>=2)
