"""Linear equations and explicit witnesses for streams with factor histograms.

Complete deterministic machines use integer-vector transition weights.
States and letters are indexed from zero. The initial state is zero.
"""
from collections import Counter,deque
from fractions import Fraction as Q
from itertools import product
from math import lcm,gcd

from ranks import dot,echelon


class Machine:
    def __init__(self,nxt,weight):
        self.states = range(len(nxt))
        self.alphabet = range(len(nxt[0]))
        self.width = len(weight[0][0])
        self.nxt = tuple(map(tuple,nxt))
        self.weight = tuple(tuple(tuple(v) for v in r) for r in weight)
        assert all(len(nxt[i])==len(weight[i])==len(self.alphabet)
                   and all(nxt[i][a] in self.states and len(weight[i][a])==self.width
                           for a in self.alphabet) for i in self.states)

    def run(self,w,state=0):
        total = [0]*self.width
        for a in w:
            for j,x in enumerate(self.weight[state][a]):
                total[j] += x
            state = self.nxt[state][a]
        return state,tuple(total)

    def shortest(self):
        result = {p:paths(self.nxt,p) for p in self.states}
        assert all(len(v)==len(self.states) for v in result.values())
        return result


def paths(delta,start):
    result = {start:()}
    q = deque([start])
    while q:
        v = q.popleft()
        for a,w in enumerate(delta[v]):
            if w not in result:
                result[w] = result[v]+(a,)
                q.append(w)
    return result


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y,strict=True))


def offset(M,p,w):
    return M.run(w,p)[1]


def suffix(s,w):
    return (s+w)[-len(s):] if s else ()


def factors(w,K):
    return Counter(w[i:j] for i in range(len(w)) for j in range(i+1,min(i+K,len(w))+1))


def components(n,edges):
    """A partition represented by its smallest block members."""
    a = list(range(n))
    def root(x):
        while x!=a[x]:
            a[x] = a[a[x]]
            x = a[x]
        return x
    for x,y in edges:
        p,q = root(x),root(y)
        a[max(p,q)] = min(p,q)
    return tuple(root(x) for x in range(n))


def partitions(M):
    """Equivalence closures after a common past of length 0, 1, ..."""
    cur = (0,)*len(M.states)
    while True:
        yield cur
        pairs = ((M.nxt[p][a],M.nxt[q][a]) for p,q in enumerate(cur) if p!=q
                 for a in M.alphabet)
        nxt = components(len(cur),pairs)
        assert all(cur[i]==cur[v] for i,v in enumerate(nxt))
        if nxt==cur:
            break
        cur = nxt


def partition(M,j):
    assert j>=0
    for t,part in enumerate(partitions(M)):
        if j==t:
            break
    return part,t


def contexts(M,j):
    """Actual common suffixes along a spanning forest of each block.

    Only used when producing explicit separating words.
    """
    old = [(0,p,()) for p in M.states if p]
    for _ in range(j):
        new = []
        rep = list(M.states)
        for p,q,w in old:
            for a in M.alphabet:
                u,v = M.nxt[p][a],M.nxt[q][a]
                i,t = rep[u],rep[v]
                if i!=t:
                    rep = [i if r==t else r for r in rep]
                    new.append((u,v,w+(a,)))
        old = new
    forest = [[] for p in M.states]
    for p,q,w in old:
        forest[p].append((q,w))
        forest[q].append((p,w))
    return forest


def path_pairs(forest,p,q):
    prev = {p:None}
    todo = deque([p])
    while q not in prev:
        t = todo.popleft()
        for v,s in forest[t]:
            if v not in prev:
                prev[v] = (t,s)
                todo.append(v)
    while p!=q:
        u,s = prev[q]
        yield u,q,s
        q = u


def equations(M,part):
    """Test a single state potential against a forest of pair differences."""
    for p,q in enumerate(part):
        if p==q:
            continue
        for a in M.alphabet:
            row = [0]*len(part)
            row[p] += 1
            row[q] -= 1
            row[M.nxt[p][a]] -= 1
            row[M.nxt[q][a]] += 1
            yield row,sub(M.weight[p][a],M.weight[q][a]),(p,q,a)


def int_scale(vec):
    den = lcm(*(t.denominator for t in vec))
    div = gcd(*(int(t*den) for t in vec))
    return Q(den,div or 1)


def independent(rows):
    """A basis among the rows with their original witnesses retained."""
    pivots = {}
    for raw,tag in rows:
        a = list(map(Q,raw))
        for i,u in pivots.items():
            if a[i]:
                a = [x-a[i]*v for x,v in zip(a,u,strict=True)]
        j = next((i for i,x in enumerate(a) if x),None)
        if j is not None:
            pivots[j] = [v/a[j] for v in a]
            yield raw,tag


def eliminate(system):
    """Compute left-null relations with their exact integer coefficients."""
    pivots = {}
    for left,right,tag in system:
        a,b,c = list(map(Q,left)),list(map(Q,right)),{tag:Q(1)}
        for i,(u,v,w) in pivots.items():
            scale = a[i]
            if scale:
                a = [x-scale*y for x,y in zip(a,u,strict=True)]
                b = [x-scale*y for x,y in zip(b,v,strict=True)]
                for k,z in w.items():
                    c[k] = c.get(k,0)-scale*z
        j = next((i for i,x in enumerate(a) if x),None)
        if j is not None:
            t = a[j]
            pivots[j] = ([x/t for x in a],[x/t for x in b],{k:x/t for k,x in c.items() if x})
        elif any(b):
            t = int_scale(c.values())
            assert all((x*t).denominator==1 for x in c.values())
            yield tuple(int(x*t) for x in b),{k:int(t*x) for k,x in c.items() if x}


def cycles(delta):
    """A generating set of nonnegative closed walks for each SCC."""
    rev = {p:[] for p in delta}
    for p in delta:
        for a,q in enumerate(delta[p]):
            rev[q].append((p,a))
    seen = set()
    for root in delta:
        if root in seen:
            continue
        start = paths(delta,root)
        end = {root:()}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for u,a in rev[v]:
                if u in start and u not in end:
                    end[u] = (a,)+end[v]
                    queue.append(u)
        seen.update(end)
        for p in end:
            if p!=root:
                yield root,start[p]+end[p]
            for a,t in enumerate(delta[p]):
                if t in end:
                    yield root,start[p]+(a,)+end[t]


def synchronous(M):
    graph = {(p,q):[(M.nxt[p][a],M.nxt[q][a]) for a in M.alphabet]
             for p,q in product(M.states,repeat=2)}
    for (p,q),w in cycles(graph):
        assert M.run(w,p)[0]==p and M.run(w,q)[0]==q
        v = sub(offset(M,p,w),offset(M,q,w))
        if any(v):
            yield v,("repeat",p,q,w)


def dimensions(M,K):
    """Return the two exponents and proofs of the independent directions."""
    assert K>=1
    part,depth = partition(M,K-1)
    shifts = list(independent(synchronous(M)))
    certs = list(independent(eliminate(equations(M,part))))
    full = list(independent(shifts+certs))
    assert len(full)==len(certs)
    return len(shifts),len(full),depth,full


def context_product(M,K):
    """Exponential reference oracle. Compare all cycles with their K-gram vectors."""
    assert K>=1
    grams = list(product(M.alphabet,repeat=K))
    index = {g:i for i,g in enumerate(grams)}
    G = {}
    for s in product(M.alphabet,repeat=K-1):
        for p in set(M.run(s,q)[0] for q in M.states):
            G[p,s] = [(M.nxt[p][a],suffix(s,(a,))) for a in M.alphabet]
    hist,vals = [],[]
    for (p,s),w in cycles(G):
        vec = [0]*len(grams)
        for a in w:
            vec[index[s+(a,)]] += 1
            s = suffix(s,(a,))
        hist.append(vec)
        vals.append(vec+list(offset(M,p,w)))
    def rank(rows):
        return len(echelon(rows,len(rows[0]))[1])
    return rank(vals)-rank(hist)


def witness(M,K,coeff,pasts=None):
    """Return a fixed start and two real loops for a signed null relation.

    Inserting a letter between an access path and a common bridge costs
    its own weight plus a potential difference. Contributions to short
    counts have an additional term depending only on context and letter.
    """
    j = K-1
    forest = contexts(M,j) if pasts is None else None
    route = M.shortest()
    bridge = (0,)*j
    base = M.run(bridge)[0]
    # Every return has the same first j letters and ends back at the
    # starting lifted vertex (base,bridge).
    back = [bridge+route[M.run(bridge,p)[0]][0]+bridge for p in M.states]
    words = [[],[]]
    excess = [0]*len(M.states)
    for (p,q,a),c in coeff.items():
        pairs = path_pairs(forest,p,q) if pasts is None else [(p,q,pasts[p,q])]
        for u,v,s in pairs:
            for t,b in ((u,c),(v,-c)):
                before = next(r for r in M.states if M.run(s,r)[0]==t)
                access = route[base][before]+s
                end = M.nxt[t][a]
                inserted = access+(a,)+back[end]
                unchanged = access+back[t]
                excess[t] += b
                excess[end] -= b
                words[int(b<0)].extend(inserted*abs(b))
                words[int(b>0)].extend(unchanged*abs(b))
    assert not any(excess)
    a,b = map(tuple,words)
    assert len(a)==len(b)
    return bridge,a,b


def hard_family(M,K,tag,t):
    """Vary the split point in two runs of a common periodic word."""
    _,p,q,w = tag
    pad = (K+len(w)-2)//len(w)
    route = M.shortest()
    lead = route[0][p]
    middle = route[p][q]
    end = route[q][0]
    def word(i):
        return lead+w*(pad+i)+middle+w*(pad+t-i)+end
    return tuple(word(i) for i in range(t+1))


def solve_gradients(M,j,form):
    part,_ = partition(M,j)
    a = [row+[dot(form,w)] for row,w,_ in equations(M,part)]
    mat,indices = echelon(a,len(M.states))
    assert not any(row[-1] for row in mat[len(indices):])
    z = [Q(0)]*len(M.states)
    for row,index in zip(mat,indices):
        z[index] = row[-1]
    return z


def discrepancy(M,form):
    """Exact maximal difference vs state zero over arbitrary common inputs."""
    n = len(M.states)
    best = {(p,q):0 for p,q in product(M.states,repeat=2)}
    for _ in range(n*n):
        old = best
        best = {(p,q):max([0]+[dot(form,sub(M.weight[p][a],M.weight[q][a]))+
                              old[M.nxt[p][a],M.nxt[q][a]] for a in M.alphabet])
                for p,q in old}
        if best==old:
            return max(t for (p,q),t in best.items() if p==0 or q==0)
    raise ValueError("The proposed direction has an unbounded discrepancy.")


def compile_plan(M,K,N):
    """Full-profile upper bound with explicit counter scales and moduli."""
    assert K>=1 and N>=1
    h,r,j,directions = dimensions(M,K)
    v = M.width
    unit = [tuple(int(i==t) for t in range(v)) for i in range(v)]
    B = [u for u,tag in independent(directions+[(e,None) for e in unit])]
    a,pivots = echelon([list(row)+list(e) for row,e in zip(B,unit,strict=True)],v)
    assert len(pivots)==v
    result = []
    for i in range(v):
        scale = lcm(*(row[v+i].denominator for row in a))
        form = tuple(int(scale*row[v+i]) for row in a)
        assert all(dot(form,row)==(scale if i==k else 0) for k,row in enumerate(B))
        cap = max(abs(dot(form,m)) for w in M.weight for m in w)
        z = None
        if i<h:
            kind,bound = "raw",N*cap
        elif i<r:
            kind = "averaged"
            defect = discrepancy(M,form)
            bound = Q(N*defect,K)
        else:
            kind = "local"
            z = solve_gradients(M,j,form)
            bound = j*cap+2*max(map(abs,z))
        if bound>N*cap:
            kind,bound,z = "raw",N*cap,None
        mod = int(2*bound)+1
        result.append((form,scale,kind,bound,mod,z))
    return K,j,B,result


def encode(M,plan,word):
    """A streaming encoder. It does not keep the free histogram."""
    rows = plan[-1]
    v = [0]*len(rows)
    p = 0
    for a in word:
        for i,(form,scale,kind,bound,mod,z) in enumerate(rows):
            v[i] = (v[i]+dot(form,M.weight[p][a]))%mod
        p = M.nxt[p][a]
    return tuple(v)


def decode(M,plan,residues,hist):
    """Recover every component using only residues and short counts."""
    K,j,B,rows = plan
    result = [Q(0)]*len(rows)
    base = (0,)*M.width
    values = {t:offset(M,0,t) for t in hist}
    values[()] = base
    for i,(form,scale,kind,bound,mod,z) in enumerate(rows):
        estimate = Q(0)
        if kind=="averaged":
            for t,n in hist.items():
                dw = sub(values[t],values[t[:-1]])
                if len(t)>1:
                    dw = sub(dw,sub(values[t[1:]],values[t[1:-1]]))
                estimate += Q(n*(K+1-len(t))*dot(form,dw),K)
        elif kind=="local":
            for t,n in hist.items():
                if len(t)==j+1:
                    s,a = t[:-1],t[-1]
                    p = M.run(s)[0]
                    val = dot(form,M.weight[p][a])-z[p]+z[M.nxt[p][a]]
                    estimate += n*val
        hi = (estimate+bound).__floor__()
        value = hi-((hi-residues[i])%mod)
        assert estimate-bound<=value<=estimate+bound
        for u,b in enumerate(B[i]):
            result[u] += Q(value*b,scale)
    assert all(t.denominator==1 for t in result)
    return tuple(map(int,result))
