"""Polynomial certificates for growth of rational completion rank under strict powers.

The two cycle and zero-pattern tests follow Hadwin, Harrison and Ward (2006).
Returned witnesses are either an alternating cycle, or a decomposition into
two vectors and component levels with strict descent on prescribed active zeros.
"""
from collections import deque
from fractions import Fraction as Q
from itertools import product
from math import prod

from products import rank


def tree_path(a,b,parent):
    def up(i):
        path = []
        while i is not None:
            path.append(i)
            i = parent[i]
        return path
    left,right = up(a),up(b)
    assert left[-1]==right[-1]
    while left and right and left[-1]==right[-1]:
        common = left.pop()
        right.pop()
    return left+[common]+right[::-1]


def cycle_certificate(M,n,vertices):
    """Return consecutive rows and the column between row i and row i+1."""
    assert len(set(vertices))==len(vertices) and len(vertices)%2==0
    if vertices[0]>=n:
        vertices = vertices[1:]+vertices[:1]
    rows,cols = tuple(vertices[::2]),tuple(v-n for v in vertices[1::2])
    k = len(rows)
    assert k>=2 and all(0<=j<len(M[0]) for j in cols)
    x = prod(M[i][j] for i,j in zip(rows,cols))
    y = prod(M[i][j] for i,j in zip(rows[1:]+rows[:1],cols))
    assert x!=y
    return dict(case="exponential",rows=rows,cols=cols,products=(x,y),
                lower=Q(k,k-1))


def analyze(M):
    assert M and M[0] and all(len(v)==len(M[0]) for v in M)
    n,p = len(M),len(M[0])
    adj = [[] for _ in range(n+p)]
    zeros = []
    for i,w in enumerate(M):
        for j,a in enumerate(w):
            if a is None:
                continue
            if a==0:
                zeros.append((i,n+j))
            else:
                adj[i].append((n+j,a))
                adj[n+j].append((i,a))
    comp = [-1]*(n+p)
    weight = [Q(0)]*(n+p)
    parent = [None]*(n+p)
    count = 0
    for root in range(n+p):
        if comp[root]>=0 or not adj[root]:
            continue
        comp[root],weight[root] = count,Q(1)
        count += 1
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for u,a in adj[v]:
                if comp[u]<0:
                    parent[u] = v
                    comp[u] = comp[v]
                    weight[u] = Q(a)/weight[v]
                    queue.append(u)
                elif weight[v]*weight[u]!=a:
                    return cycle_certificate(M,n,tree_path(v,u,parent))
    # A zero with both endpoints live requires a strict decrease in level.
    # Keep one original edge per pair of components.
    arcs = [dict() for _ in range(count)]
    for i,j in zeros:
        if comp[i]>=0 and comp[j]>=0:
            arcs[comp[i]][comp[j]] = i,j
    # Remove sinks. If a directed cycle remains, lift it through the trees
    # of nonzero entries. Each chosen zero is in the same parity class.
    incoming = [[] for _ in arcs]
    degree = list(map(len,arcs))
    for i,out in enumerate(arcs):
        for j in out:
            incoming[j].append(i)
    queue = deque(i for i,d in enumerate(degree) if d==0)
    levels = [0]*count
    while queue:
        v = queue.popleft()
        for u in incoming[v]:
            levels[u] = max(levels[u],1+levels[v])
            degree[u] -= 1
            if not degree[u]:
                queue.append(u)
    if any(degree):
        u = next(i for i,d in enumerate(degree) if d)
        seen,edges = {},[]
        while u not in seen:
            seen[u] = len(edges)
            v = next(j for j in arcs[u] if degree[j])
            edges.append(arcs[u][v])
            u = v
        edges = edges[seen[u]:]
        vertices = []
        for t,(i,j) in enumerate(edges):
            next_i = edges[(t+1)%len(edges)][0]
            vertices.extend(tree_path(j,next_i,parent))
        return cycle_certificate(M,n,vertices)
    h = max(levels,default=0)
    lv = [levels[j] if j>=0 else 0 for j in comp]
    kind = "zero" if count==0 else ("constant" if h==0 else "linear")
    answer = dict(case=kind, height=h, left=weight[:n], right=weight[n:],
                  left_level=lv[:n],right_level=lv[n:])
    if h:
        i,j = next(pair for out in arcs if out for pair in out.values())
        # Row i has a zero on column j, with nonzero opposite corners.
        # Reorder to [nonzero, ?] over [zero, nonzero].
        top = adj[j][0][0]
        last = adj[i][0][0]-n
        answer["triangle"] = (top,i,j-n,last)
    return answer


def power_entry(cert,I,J):
    """Evaluate the constructed factorization at one tuple of row/column indices."""
    if sum(cert["left_level"][i] for i in I)!=sum(cert["right_level"][j] for j in J):
        return 0
    return prod(cert["left"][i] for i in I)*prod(cert["right"][j] for j in J)


def check_certificate(M,c):
    if c["case"]=="exponential":
        I,J = c["rows"],c["cols"]
        k = len(I)
        assert len(J)==len(set(I))==len(set(J))==k and k>=2
        X = [[int(i==j)-int(i==(j+1)%k) for j in range(k)] for i in range(k)]
        Y = [[M[r][s]*X[i][j] if X[i][j] else 0 for j,s in enumerate(J)]
             for i,r in enumerate(I)]
        assert rank(X)==k-1 and rank(Y)==k
        assert c["lower"]==Q(k,k-1)
        return
    for i,w in enumerate(M):
        for j,x in enumerate(w):
            if x is not None:
                assert power_entry(c,[i],[j])==x
                if c["left"][i] and c["right"][j]:
                    assert c["left_level"][i]>=c["right_level"][j]
    if c["case"]=="linear":
        i,k,j,l = c["triangle"]
        assert M[i][j] and M[k][l] and M[k][j]==0 and M[i][l] is None
    if c["case"]=="zero":
        assert all(x in (None,0) for w in M for x in w)


def simple_cycle(k,last=2):
    """Two matching products 1 and last, all other entries unspecified."""
    assert k>=2
    M = [[None]*k for _ in range(k)]
    for i in range(k):
        M[i][i] = 1
        M[(i+1)%k][i] = 1 if i<k-1 else last
    return M


def delete_rows(M,excluded):
    return [w for i,w in enumerate(M) if i not in excluded]


def construct_cycle(M,n):
    """Assign each row tuple to a product of acyclic row subproblems.

    Uses the maximum uncovered weight determined exactly for small powers.
    Returns a rank factorization as row and column vectors, in tuple order.
    """
    m = len(M)
    assert M==simple_cycle(m,M[0][-1]) and M[0][-1] not in (None,0,1)
    parts = [analyze(delete_rows(M,{i})) for i in range(m)]
    assert all(c["case"]=="constant" for c in parts)
    ids = list(product(range(m),repeat=n))
    # Index each row in the product by a word over the omitted-position alphabet.
    covers = []
    for omitted in ids:
        cover = 0
        for pos,word in enumerate(ids):
            if all(a!=b for a,b in zip(word,omitted)):
                cover |= 1<<pos
        covers.append(cover)
    remain = (1<<len(ids))-1
    selected,assignment = [],{}
    while remain:
        best = max(range(len(ids)),key=lambda i:(covers[i]&remain).bit_count())
        gained = covers[best]&remain
        assert gained
        while gained:
            first = gained & -gained
            assignment[first.bit_length()-1] = len(selected)
            gained ^= first
        selected.append(ids[best])
        remain &= ~covers[best]
    left = []
    for pos,u in enumerate(ids):
        j = assignment[pos]
        a = prod(parts[k]["left"][i-int(i>k)] for i,k in zip(u,selected[j]))
        left.append((j,a))
    right = [[prod(parts[k]["right"][i] for i,k in zip(v,o)) for o in selected]
             for v in ids]
    return ids,left,right
