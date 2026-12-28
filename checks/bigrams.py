"""Count independent bigram statistics via strongly connected components."""
from math import comb,factorial


def add(A,B,c=1):
    return tuple(a+c*b for a,b in zip(A,B,strict=True))


def times(A,B):
    result = [0]*len(A)
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B[:len(A)-i]):
                result[i+j] += a*b
    return tuple(result)


def counts(k,cap=None):
    """Return (strong,walk,cyclic) by active vertex count, then edge count."""
    stop = k+1 if cap is None else min(cap,k+1)
    one = (1,)+(0,)*k
    zero = (0,)*(k+1)
    def all_edges(e):
        return tuple(comb(e,i) for i in range(k+1))
    C,S,W,T,Z = [one],[zero],[zero],[zero],[zero]
    for n in range(1,stop+1):
        c = zero
        for j in range(n):
            # After choosing j vertices in a marked set of source SCCs,
            # (n-j)^2+j*(n-j) directed edges remain unconstrained.
            c = add(c,times(C[j],all_edges(n*(n-j))),-comb(n,j))
        C.append(c)
        s = add(zero,c,-1)
        for j in range(1,n):
            s = add(s,times(S[j],C[n-j]),-comb(n-1,j-1))
        S.append(s)
        assert min(s)>=0
        w,t = s,add(zero,s,n)
        for j in range(1,n):
            b = (0,)+times(S[j],T[n-j])[:-1]
            w = add(w,b,j*comb(n,j))
            t = add(t,b,j*j*comb(n,j))
        W.append(w)
        T.append(t)
        z = list(w)
        z[n-1] -= factorial(n)
        assert min(z)>=0
        Z.append(tuple(z))
    return S,W,Z


def dimensions(m,k,K=0,choice=False):
    """K=None gives the eventual dimension. k=0 has no score information."""
    assert m>=1 and k>=0 and (K is None or K>=0)
    if not k:
        return 0
    S,W,Z = counts(k,m)
    total = sum(comb(m,j)*sum(a) for j,a in enumerate(Z))
    if K is not None:
        for j in range(max(2,K+1),min(k+1,m)+1):
            total += comb(m,j)*factorial(j)
    if choice:
        if m<k+1:
            raise ValueError("Use direct comparison ranks for small saturated alphabets.")
        if K in (0,1):
            total -= 1
    return total


def eligible(edges):
    """Classify a set via all reachable walks on its original graph."""
    if not edges:
        return "empty"
    adj = {}
    for j,(a,b) in enumerate(edges):
        adj.setdefault(a,[]).append((b,j))
    queue = [(a,0) for a in adj]
    seen = set(queue)
    for x,mask in queue:
        if mask+1==1<<len(edges):
            vertices = set(z for e in edges for z in e)
            return "path" if len(edges)<len(vertices) else "cyclic"
        for b,j in adj.get(x,()):
            item = b,mask|(1<<j)
            if item not in seen:
                seen.add(item)
                queue.append(item)
    return "none"


def features(w,k,K=0):
    """Sparse endpoint difference for the bigram zeta basis."""
    result = {}
    for i in range(len(w)):
        support = set()
        for j in range(i+1,len(w)):
            support.add((w[j-1],w[j]))
            if len(support)>k:
                break
            if j-i+1>K:
                key = frozenset(support)
                result[key] = result.get(key,0)+(-1)**(j-i+1)
    return result
