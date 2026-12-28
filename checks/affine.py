"""Exact state counts for machines with finitely many linear parts.

Requires islpy. All machines have a total deterministic transition table.
An output is a total single-valued Presburger relation. We use zero initial
registers, one integer output and no tests of registers during transitions.
"""
from collections import defaultdict, deque
from itertools import product
import islpy as isl

from ranks import basis

D = isl.dim_type
CTX = isl.DEFAULT_CONTEXT


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def apply(A,x):
    return tuple(sum(t*y for t,y in zip(row,x,strict=True)) for row in A)


def unit(d):
    return tuple(tuple(int(i==j) for j in range(d)) for i in range(d))


def compose(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col,strict=True))
                       for col in zip(*B)) for row in A)


def block(A,B):
    m,n = len(A),len(B)
    return tuple(row+(0,)*n for row in A)+tuple((0,)*m+row for row in B)


# A linear set is (base, sorted period vectors). A semilinear set is a
# frozenset of linear sets. These pruning tests only remove certified subsets.
def reduce_union(terms):
    terms = set(terms)
    keep = set()
    for t in terms:
        v,P = t
        for s in terms:
            if s==t:
                continue
            w,Q = s
            if (v==w or tuple(a-b for a,b in zip(v,w)) in Q) and set(P)<=set(Q):
                break
        else:
            keep.add(t)
    return frozenset(keep)


def plus(A,B):
    return reduce_union((add(a,b),tuple(sorted(set(P)|set(Q))))
                        for a,P in A for b,Q in B)


def kleene(A,zero):
    # (b+P*)* is {0} union (b+({b} union P)*). In a commutative
    # monoid the star of a union is the sum of the stars.
    free = set()
    others = []
    for t,P in sorted(A):
        if t==zero:
            free.update(P)
        elif not P:
            free.add(t)
        else:
            others.append((t,tuple(sorted(set(P)|{t}))))
    res = frozenset({(zero,tuple(sorted(free)))})
    for term in others:
        res = plus(res,frozenset({(zero,()),term}))
    return res


def path_sums(vertices,start,edges,d):
    """Regular path sums by state elimination over semilinear sets."""
    zero = (0,)*d
    # Use a synthetic source and terminal copies, so each live vertex
    # can be eliminated once. Tags keep vertices disjoint.
    source = ("in",)
    out = {u:("end",u) for u in vertices}
    graph = defaultdict(dict)
    def insert(u,v,label):
        graph[u][v] = reduce_union(graph[u].get(v,frozenset())|label)
    one = frozenset({(zero,())})
    insert(source,start,one)
    for u in vertices:
        insert(u,out[u],one)
    for u,v,w in edges:
        insert(u,v,frozenset({(w,())}))
    remaining = list(vertices)
    while remaining:
        v = min(remaining,key=lambda a:len(graph[a])*sum(a in g for g in graph.values()))
        remaining.remove(v)
        cycles = kleene(graph[v].pop(v,frozenset()),zero)
        targets = list(graph.pop(v).items())
        for u in list(graph):
            if v not in graph[u]:
                continue
            middle = plus(graph[u].pop(v),cycles)
            for dst,B in targets:
                insert(u,dst,plus(middle,B))
    return {u:graph[source].get(out[u],frozenset()) for u in vertices}


def effects(table,cutoff=160):
    """Group path effects by start, finish and total linear part.

    Explore backwards from (finish,identity). A state records the action
    of the already processed suffix on a previous update. The cutoff is
    a resource guard for this small implementation, not a finiteness test.
    """
    d = len(next(iter(table.values()))[0][2])
    prev = defaultdict(list)
    result = defaultdict(list)
    for q,edges in table.items():
        for p,A,b in edges:
            prev[p].append((q,A,b))
    for end in table:
        init = (end,unit(d))
        nodes = {init:0}
        queue = deque([init])
        E = []
        while queue:
            v = queue.popleft()
            p,H = v
            for q,A,b in prev[p]:
                u = q,compose(H,A)
                if u not in nodes:
                    if len(nodes)>=cutoff:
                        raise ValueError("Reverse graph exceeded resource guard")
                    nodes[u] = len(nodes)
                    queue.append(u)
                E.append((nodes[v],nodes[u],(1,)+apply(H,b)))
        sums = path_sums(range(len(nodes)),0,E,d+1)
        for (start,H),i in nodes.items():
            for t,P in sorted(sums[i]):
                result[start].append((end,H,t,P))
    return result


def paired(table):
    return {(s,t):[((p,q),block(A,B),a+b)
            for (p,A,a),(q,B,b) in zip(table[s],table[t],strict=True)]
            for s,t in product(table,repeat=2)}


def expression(constant,terms):
    s = str(constant)
    for a,t in terms:
        if a:
            s += ("+" if a>0 else "-")+str(abs(a))+"*"+t
    return "("+s+")"


def exists(names,conditions):
    s = " and ".join("("+item+")" for item in conditions)
    return ("exists ("+",".join(names)+" : "+s+")") if names else s


def instantiate(H,t,P,x):
    k = ["k"+str(i) for i in range(len(P))]
    amounts = [expression(a,[(p[j],v) for p,v in zip(P,k)] +
                          (list(zip(H[j-1],x,strict=True)) if j else []))
               for j,a in enumerate(t)]
    return amounts[0],amounts[1:],k,[v+">=0" for v in k]


def braces(parts):
    assert parts
    return "[H] -> { "+"; ".join(parts)+" }"


def integer(s):
    return int(s.to_python())


def exponent(S):
    """Dimension of the projected recession cone of each nonempty piece.

    H is forgotten before this call. Auxiliaries introduced for congruences
    are lifted into integer coordinates and projected out in linear algebra.
    """
    assert S.dim(D.param)==0
    n = S.dim(D.set)
    result = 0
    for b in S.get_basic_sets():
        if b.is_empty():
            continue
        for lifted in b.to_set().lift().flatten().get_basic_sets():
            if lifted.is_empty():
                continue
            cone = isl.BasicSet.universe(lifted.space)
            for c in lifted.get_constraints():
                cone = cone.add_constraint(c.set_constant_val(isl.Val.zero(CTX)))
            hull = cone.affine_hull()
            m = hull.dim(D.set)
            assert hull.dim(D.div)==0 and m>=n
            E = [tuple(integer(c.get_coefficient_val(D.set,j)) for j in range(m))
                 for c in hull.get_constraints() if c.is_equality()]
            rank = len(basis(E,m))
            hidden = len(basis([r[n:] for r in E],m-n))
            result = max(result,n-rank+hidden)
    return result


def select_one(relation):
    """Deterministic selection without a global lexicographic optimization.

    All choices have the same optimal name count. Give priority to pieces
    that are already functions. Break ties using the order of the pieces
    in this compilation, and optimize only the remaining local fibers.
    """
    if relation.is_single_valued():
        return relation
    candidates = []
    for piece in relation.get_basic_maps():
        m = piece.to_map()
        candidates.append((not m.is_single_valued(),piece.n_constraint(),m))
    candidates.sort(key=lambda item:item[:2])
    unseen = relation.domain().coalesce()
    result = isl.Map.empty(relation.space)
    for multiple,_,m in candidates:
        part = m.intersect_domain(unseen)
        if part.is_empty():
            continue
        result = result.union(part.lexmin() if multiple else part)
        unseen = unseen.subtract(m.domain()).coalesce()
        if unseen.is_empty():
            break
    assert unseen.is_empty()
    return result.coalesce()


class Transducer:
    """Actions are (next_control, matrix, translation) in alphabet order."""
    def __init__(self,table,output):
        assert set(table)==set(range(len(table))) and all(len(w)==len(table[0]) for w in table.values())
        self.table = table
        self.d = d = len(table[0][0][2])
        self.output = output
        self.X = X = ["x"+str(i) for i in range(d)]
        self.Y = Y = ["y"+str(i) for i in range(d)]
        self.from_vars = left = "[a,p,"+",".join(X)+"]"
        self.to_vars = right = "[b,q,"+",".join(Y)+"]"
        parts = []
        for end,A,t,P in effects(table)[0]:
            length,ys,k,checks = instantiate(A,t,P,["0"]*d)
            eqs = [f"{x}={b}" for x,b in zip(X,ys)]
            clause = exists(k,checks+eqs+["a="+length,f"p={end}","a<=H"])
            parts.append(left+" : "+clause)
        self.reachable = isl.Set(braces(parts)).coalesce()
        parts = [[],[]]
        for (p,q),summaries in effects(paired(table)).items():
            for (e,f),A,t,P in summaries:
                length,z,k,checks = instantiate(A,t,P,X+Y)
                both = checks+[f"p={p}",f"q={q}",output(e,z[:d],"u"),
                               output(f,z[d:],"v"),"u!=v"]
                for bounded in (0,1):
                    condition = both+(["a+"+length+"<=H"] if bounded else [])
                    parts[bounded].append(left+" -> "+right+" : "+exists(k+["u","v"],condition))
        self.bad = tuple(isl.Map(braces(g)).coalesce() for g in parts)
        # [a,p,x] -> [b,q,y] where the second key is no later than
        # the first and their outputs agree under all common continuations.
        earlier = isl.Map.lex_gt(self.reachable.space)
        self.comparable = tuple(earlier.intersect_domain(self.reachable)
                                .intersect_range(self.reachable).subtract(t).coalesce()
                                for t in self.bad)
        self.names = tuple(self.reachable.subtract(g.domain()).coalesce()
                           for g in self.comparable)
        self.degree = exponent(self.names[0].project_out(D.param,0,1))
        self._normal = {}

    def count(self,H,bounded=True,*,prefix=None):
        """Fewest states reached by prefixes of length at most prefix.

        The bounded machine must answer all words through H. With bounded=False
        it must answer forever. The default prefix cutoff is H.
        """
        if H<0 or (prefix is not None and not 0<=prefix<=H):
            raise ValueError("expected 0 <= prefix <= H")
        S = self.names[int(bounded)].fix_val(D.param,0,isl.Val.int_from_si(CTX,H))
        if prefix is not None:
            S = S.upper_bound_val(D.set,0,isl.Val.int_from_si(CTX,prefix))
        return integer(S.count_val())

    def births(self):
        """All unbounded names -> first horizon that forces the name."""
        size = self.names[1].dim(D.set)
        S = self.names[1].move_dims(D.set,size,D.param,0,1)
        at = isl.Map.from_domain(S).move_dims(D.out,0,D.in_,size,1)
        forced = at.lexmin().coalesce()
        universe = self.names[0].project_out(D.param,0,1)
        assert forced.is_single_valued() and forced.domain().is_equal(universe)
        later = isl.Map("{ [H] -> [J] : J>=H }")
        assert forced.apply_range(later).is_equal(at)
        assert forced.is_subset(isl.Map("{ "+self.from_vars+" -> [H] : H>=a }"))
        return forced

    def profile(self):
        """Set of (first reach, first required horizon), ignoring multiplicity."""
        return self.births().project_out(D.in_,1,1+self.d).coalesce()

    def step(self,s,i):
        p,x = s
        q,M,t = self.table[p][i]
        return q,add(apply(M,x),t)

    def normalizer(self,bounded=True):
        """Choose one covering name. It is unique for unbounded futures."""
        idx = int(bounded)
        if idx in self._normal:
            return self._normal[idx]
        ident = isl.Map.identity(self.reachable.space.map_from_set()).intersect_domain(self.reachable)
        # The first covering key must be a name, by transitivity. Restrict
        # before parametric minimization to avoid optimizing over histories
        # already proved redundant, particularly with modular constraints.
        eligible = self.comparable[idx].union(ident).intersect_range(self.names[idx]).coalesce()
        norm = select_one(eligible)
        assert norm.is_subset(eligible)
        assert norm.is_single_valued()
        assert norm.domain().is_equal(self.reachable)
        assert norm.range().is_equal(self.names[idx])
        self._normal[idx] = norm
        return norm

    def raw_transition(self,i):
        clauses = []
        for p,edges in self.table.items():
            q,A,t = edges[i]
            eqs = [f"{y}="+expression(v,zip(r,self.X)) for y,v,r in zip(self.Y,t,A)]
            clauses.append(self.from_vars+" -> "+self.to_vars+" : "+
                           exists([],eqs+["b=a+1","a<H",f"p={p}",f"q={q}"]))
        return isl.Map(braces(clauses))

    def transition(self,i,bounded=True):
        """Symbolic transition on representative states, with H as a parameter."""
        step = self.raw_transition(i).intersect_domain(self.names[int(bounded)])
        return step.apply_range(self.normalizer(bounded)).coalesce()

    def certify(self,bounded=True):
        """Check readout and inductive simulation by Presburger inclusion for every H."""
        q = int(bounded)
        reach = self.reachable
        states = self.names[q]
        init = isl.Set(braces([self.from_vars+" : H>=0 and a=0 and p=0 and "+
                               " and ".join(x+"=0" for x in self.X)]))
        assert init.is_subset(states)
        shorter = isl.Map(braces([self.from_vars+" -> "+self.to_vars+" : b<=a"]))
        sim = shorter.intersect_domain(reach).intersect_range(states).subtract(self.bad[q]).coalesce()
        assert sim.domain().is_equal(reach)
        read = isl.Map(braces([self.from_vars+" -> [c] : p="+str(i)+" and ("+
                               self.output(i,self.X,"c")+")" for i in self.table]))
        read = read.intersect_domain(reach)
        assert read.is_single_valued() and read.domain().is_equal(reach)
        assert sim.apply_range(read).is_subset(read)
        live = isl.Set(braces([self.from_vars+" : a<H"]))
        for i in range(len(self.table[0])):
            raw = self.raw_transition(i).intersect_domain(reach)
            step = self.transition(i,bounded)
            assert raw.is_single_valued() and raw.domain().is_equal(reach.intersect(live))
            assert raw.range().is_subset(reach)
            assert step.is_single_valued() and step.domain().is_equal(states.intersect(live))
            assert step.range().is_subset(states)
            assert raw.reverse().apply_range(sim).apply_range(step).is_subset(sim)
        return True
