"""Small exact instances of the adaptive exponent spectrum and binary realization.

The table representation is (n, rows). Each row contains integers, rational
Fractions or None. This routine enumerates subsets and may branch on every
unstable subset. It is a finite reference search, not a scalable optimizer.
"""
from fractions import Fraction as Q
from itertools import combinations
from map_core import normalized, kernel, shrink, compare


def faces(n):
    return [s for j in range(n,-1,-1) for s in combinations(range(n), j)]


def degree(n, table):
    return next(len(s) for s in faces(n) if not kernel(n,table,s))


def unit(n, s, i):
    return tuple(int(j == i) if j in s else None for j in range(n))


def restrict(n, table, s, core):
    """The kernel on s of the resulting rows is H(core), extended by zero."""
    for i in s:
        if i not in core:
            yield unit(n,s,i)
    for row in table:
        if all(row[i] is not None for i in core) and any(row[i] for i in core):
            yield tuple(row[j] if j in core else 0 if j in s else None for j in range(n))


def equivalents(n, table):
    """Return one equivalent table for each attainable adaptive exponent."""
    table = normalized(n,table)
    masks = faces(n)
    cores = {s:shrink(n,table,s)[0][-1] for s in masks}
    fixed = tuple(dict.fromkeys(row for s in masks if s == cores[s]
                               for row in restrict(n,table,s,s)))
    optional = [s for s in masks if s != cores[s]]
    high = max(len(s) for s,c in cores.items() if not c)
    best = degree(n,table)
    witness = table

    def descend(i,rows,already):
        nonlocal best,witness
        if already >= best:
            return
        if i == len(optional):
            q = degree(n,rows)
            if q < best:
                best,witness = q,rows
            return
        s = optional[i]
        basis = kernel(n,rows,s)
        gone = {j for j in s if all(v[j]==0 for v in basis)}
        if gone:
            # A pin already forced by a larger face can be used for free.
            # Adding any other constraint can only increase the exponent.
            descend(i+1,rows,max(already,0 if basis else len(s)))
        else:
            for j in s:
                if j not in cores[s]:
                    descend(i+1,rows+(unit(n,s,j),),max(already,len(s) if len(basis)==1 else 0))

    descend(0,fixed,0)
    out = {}
    for k in range(best,high+1):
        added = (row for s in masks if len(s)<=k for row in restrict(n,table,s,cores[s]))
        trial = tuple(dict.fromkeys((*witness,*added)))
        if degree(n,trial) != k or any(not compare(n,a,b)["transfers"]
              for a,b in ((table,trial),(trial,table))):
            raise ArithmeticError("invalid interpolation certificate")
        out[k] = trial
    return out


def bit(table,x):
    """Dyadic image test, with a parity tag on the current support."""
    s = tuple(i for i,v in enumerate(x) if v)
    value = None
    hit = True
    for row in table:
        if any(row[i] is None for i in s):
            continue
        intercept = sum(row[i] for i in s)
        score = sum(row[i]*x[i] for i in s)
        if not intercept:
            if score:
                hit = False
                break
        else:
            scale = Q(score,intercept)
            k = scale.numerator
            if (value is not None and value != scale) or scale.denominator != 1 or k < 1 or k & (k-1):
                hit = False
                break
            value = scale
    return hit == (len(s)%2 == 0)


def probes(s,x):
    """Two terminal reads. Require inputs supported within s."""
    base = 1 << max(1,sum(x).bit_length())
    return tuple(tuple(m-x[i] if i in s else 0 for i in range(len(x)))
                 for m in (base,2*base))


def evaluate(table,x):
    return tuple(None if any(v and a is None for v,a in zip(x,row,strict=True))
                 else sum((a or 0)*v for v,a in zip(x,row,strict=True)) for row in table)


def separate(table,x,y):
    """Return a short distinguishing suffix, or None if the futures agree."""
    n = len(x)
    def different(z):
        return bit(table,tuple(a+b for a,b in zip(x,z,strict=True))) != bit(
            table,tuple(a+b for a,b in zip(y,z,strict=True)))
    def first(candidates):
        return next((z for z in candidates if different(z)),None)
    a = {i for i,v in enumerate(x) if v}
    b = {i for i,v in enumerate(y) if v}
    if a == b:
        return first(probes(a,x))
    full = set(range(n))
    hit = first(probes(full,x))
    if hit is not None:
        return hit
    if not b-a:
        a,b,x,y = b,a,y,x
    s = full-{min(b-a)}
    hit = first(probes(s,x))
    if hit is not None:
        return hit
    candidates = (tuple(int(i in s)+t*(i==j) for i in range(n))
                  for j in sorted(s) for t in range(9))
    hit = first(candidates)
    if hit is None:
        raise ArithmeticError("support distinction failed")
    return hit
