"""A sharp trade-off between total continuation length and fresh starts."""
from itertools import product


def mass(r,k,s):
    """Minimum occurrences needed to expose k coordinates in s sessions."""
    assert r>=3 and 0<=k<=r and s>=1
    a,t = divmod(k,s)
    return (r-2)*((s-t)*(2**a-1)+t*(2**(a+1)-1))


def trigrams(r):
    return tuple((0,1,i+2) for i in range(r))


def history(words,mask):
    rows = []
    for i,t in enumerate(words):
        if mask>>i&1:
            rows.extend((t,t[1:-1]))
        else:
            rows.extend((t[:-1],t[1:]))
    return tuple(rows)


def appends(r,k,s):
    """One unfinished row per session. Ask just after each indicated append."""
    words = trigrams(r)
    a,t = divmod(k,s)
    i = 0
    for j in range(s):
        queries = []
        for h in range(a+int(j<t)):
            count = (r-2)*2**h
            queries.append((i,words[i]*count))
            i += 1
        yield queries


def gains(rows,L=3):
    """Savings of all singleton vocabularies, implied zero for missing words."""
    totals = {}
    for row in rows:
        stops = {}
        for i in range(len(row)):
            for n in range(2,min(L,len(row)-i)+1):
                w = row[i:i+n]
                if i>=stops.get(w,0):
                    totals[w] = totals.get(w,0)+n-1
                    stops[w] = i+n
    return totals


def markers(L):
    """A simple nonoverlapping binary subfamily for finite examples."""
    z = (L-1).bit_length()
    if L<z+2:
        return ()
    result = []
    for x in product((0,1),repeat=L-z-2):
        w = (0,)*z+(1,)+x+(1,)
        s = ''.join(map(str,w))
        if '0'*z not in s[1:] and 16*s.count('01')>=L:
            result.append(w)
    return tuple(result)
