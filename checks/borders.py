"""Single-token ranks and explicit periodic tests for self-overlap."""
from itertools import groupby


def period(w):
    return next(p for p in range(1,len(w)+1) if w[p:]==w[:-p])


def unbordered_counts(m,L):
    u = [0]
    for j in range(1,L+1):
        u.append(m**j-sum(u[i]*m**(j-2*i) for i in range(1,1+j//2)))
    return u


def dimension(m,L,K=0,choice=False):
    assert m>=1 and L>=2
    u = unbordered_counts(m,L)
    n = L if K is None else min(K,L)
    return sum(m**j for j in range(2,L+1))-sum(u[2:n+1])-int(choice and not sum(u[2:n+1]))


def words_for_tail(tokens,K):
    """A polynomial-size set of test words for any single-token menu."""
    if not tokens:
        return
    ordered = sorted(((period(t),t) for t in tokens))
    L = max(map(len,tokens))
    for p,group in groupby(ordered,key=lambda t:t[0]):
        groups = {}
        for _,t in group:
            if p==len(t):
                if len(t)>K:
                    yield t
                continue
            d = (len(t)+p-1)//p
            groups.setdefault((t[:p],d*p-len(t)),[]).append(d)
        for (root,skip),lengths in groups.items():
            start = (max(L,K+1)+skip+p-1)//p
            for i in range(start,start+sum(lengths)):
                x = root*i
                yield x[:-skip] if skip else x


def witness_rank(tokens,K):
    """Length-eventual lower certificate by exact endpoint differences."""
    from locality import curvature
    from series import Span
    basis = Span()
    largest = count = 0
    for w in words_for_tail(tokens,K):
        assert len(w)>K
        basis.add(tuple(curvature(w,(t,)) for t in tokens))
        largest = max(largest,len(w))
        count += 1
    return len(basis.vectors),count,largest
