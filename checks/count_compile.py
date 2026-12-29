"""Synthesize streaming machines for total Presburger count queries.

Only compilation imports islpy. Public input is a parameter-free isl.Map
on a flat nonempty input tuple, with a flat nonempty integer output tuple.
"""
from fractions import Fraction as Q
from math import lcm
from itertools import combinations
import islpy as isl

from ranks import basis, echelon, integer_ray
from count_runtime import (Normalizer, RegisterMachine, Formula, Readout,
                           dot, weights, support, below)

D=isl.dim_type
CTX=isl.DEFAULT_CONTEXT

def names(n,p):
    return tuple(p+str(i) for i in range(n))

def vec(xs):
    return "["+",".join(xs)+"]"

def space(X,checks):
    return isl.Set("{ "+vec(X)+" : "+(" and ".join(checks) or "true")+" }")

def relation(X,Y,checks):
    left=X if isinstance(X,str) else vec(X)
    right=Y if isinstance(Y,str) else vec(Y)
    return isl.Map("{ "+left+" -> "+right+" : "+(" and ".join(checks) or "true")+" }")

def wrap(X,Y):
    return "["+vec(X)+" -> "+vec(Y)+"]"

def form(row,X):
    return "+".join(f"({a}*{v})" for a,v in zip(row,X,strict=True) if a) or "0"

def unit(n,i):
    return tuple(int(i==j) for j in range(n))

def num(v):
    if not v.is_int():
        raise ArithmeticError(f"Expected a finite integer, got {v}")
    return int(str(v))

def val(i):
    return isl.Val.read_from_str(CTX,str(i))

def point(p,n):
    return tuple(num(p.get_coordinate_val(D.set,j)) for j in range(n))

def expression(a):
    n=a.dim(D.in_)
    d=a.dim(D.div)
    def linear(t,k):
        C=lambda j: Q(str(t.get_coefficient_val(D.div,j)))
        if t.is_nan() or any(C(j) for j in range(k,t.dim(D.div))):
            raise ValueError("Unresolved floor division")
        coeff=[Q(str(t.get_constant_val()))]+[
            Q(str(t.get_coefficient_val(D.in_,j))) for j in range(n)]+[C(j) for j in range(k)]
        den=lcm(*(v.denominator for v in coeff))
        return int(den*coeff[0]),tuple(int(den*v) for v in coeff[1:]),den
    return Formula(tuple(linear(a.get_div(j),j) for j in range(d)),linear(a,d))

def emit(graph):
    if not graph.is_single_valued():
        raise ValueError("Ambiguous output")
    pieces=[]
    graph.as_pw_multi_aff().foreach_piece(lambda region,v: pieces.append((region,v)))
    result=[]
    for region,v in pieces:
        outputs=tuple(expression(v.get_aff(i)) for i in range(graph.dim(D.out)))
        for poly in region.compute_divs().get_basic_sets():
            guards=tuple((c.is_equality(),expression(c.get_aff())) for c in poly.get_constraints())
            result.append((guards,outputs))
    return Readout(tuple(result))

def maximum_free(n,edges):
    for k in range(n,-1,-1):
        for T in combinations(range(n),k):
            mask=sum(1<<i for i in T)
            if all(e & ~mask for e in edges):
                return mask
    raise ValueError("Empty forbidden edge")

def orthogonal(rows,n):
    """Integral representatives for a rational kernel basis."""
    A,piv=echelon(rows,n)
    out=[]
    for j in range(n):
        if j in piv:
            continue
        v=list(unit(n,j))
        for i,p in enumerate(piv):
            v[p]=-A[i][j]
        out.append(integer_ray(v))
    return tuple(out)

class Query:
    def __init__(self,F):
        if isinstance(F,str):
            F=isl.Map(F)
        if (F.dim(D.param) or F.domain().is_wrapping() or F.range().is_wrapping()
            or min(F.dim(D.in_),F.dim(D.out))<1):
            raise ValueError("Expected fixed flat input and output tuples, no parameters")
        self.n=n=F.dim(D.in_)
        self.X=X=names(n,"x")
        self.Y=Y=names(n,"y")
        nat=self.nat=space(X,[f"{x}>=0" for x in X])
        F=F.reset_tuple_id(D.in_).reset_tuple_id(D.out).intersect_domain(nat)
        if not F.domain().is_equal(nat) or not F.is_single_valued():
            raise ValueError("Specify one answer for every natural count vector")
        self.output=F
        self.all=isl.Map.from_domain_and_range(nat,nat)
        diff=self.all.subtract(F.apply_range(F.reverse())).coalesce()
        A,B=names(n,"a"),names(n,"b")
        shift=relation(wrap(X,Y),wrap(A,B),
                       [f"{a}>={x} and {a}-{x}={b}-{y}"
                        for x,y,a,b in zip(X,Y,A,B,strict=True)])
        # The same nonnegative suffix is added on both sides.
        self.bad=shift.intersect_range(diff.wrap()).domain().unwrap().intersect(self.all).coalesce()
        self.eq=self.all.subtract(self.bad).coalesce()
        sx,sy="+".join(X),"+".join(Y)
        lower=relation(X,Y,[sx+">"+sy])
        tied=relation(X,Y,[sx+"="+sy]).intersect(isl.Map.lex_gt(nat.space))
        self.lower=self.eq.intersect(lower.union(tied)).coalesce()

    def face(self,S):
        return self.nat.intersect(space(self.X,[x+"=0" for i,x in enumerate(self.X) if not (S>>i&1)]))

    def collision(self,S):
        F=self.face(S)
        pairs=self.lower.intersect_domain(F).intersect_range(F)
        if pairs.is_empty():
            return None
        p=pairs.wrap().flatten().lexmin().sample_point()
        coords=point(p,2*self.n)
        return coords[:self.n],coords[self.n:]

    def complete(self):
        """Find the componentwise minimal left sides of all decreasing pairs."""
        nonminimal=self.lower.domain().coalesce()
        border=nonminimal
        for i in range(self.n):
            shift=relation(self.X,self.Y,[f"{y}={x}+{int(i==j)}"
                                          for j,(x,y) in enumerate(zip(self.X,self.Y,strict=True))])
            border=border.subtract(nonminimal.apply(shift))
        if not border.is_bounded():
            raise ArithmeticError("Nonfinite boundary")
        # A target is minimal iff it does not itself have a smaller equivalent.
        # Restriction avoids parametric lexmin on coupled modular domains.
        minimal=self.nat.subtract(nonminimal)
        choices=self.lower.intersect_domain(border).intersect_range(minimal)
        if not choices.is_single_valued() or not choices.domain().is_equal(border):
            raise ArithmeticError("Incomplete normal form relation")
        points=[]
        choices.wrap().flatten().foreach_point(points.append)
        pairs=sorted(point(p,self.n*2) for p in points)
        rules=tuple((a[:self.n],a[self.n:]) for a in pairs)
        T=maximum_free(self.n,[support(a) for a,b in rules])
        return self.finish(rules,T,True)

    def sparse(self):
        """One collision query at a time. No need for confluence."""
        rules=[]
        edges=[]
        while True:
            S=maximum_free(self.n,edges)
            r=self.collision(S)
            if r is None:
                return self.finish(tuple(rules),S,False)
            edges.append(support(r[0])|support(r[1]))
            rules.append(r)

    def finish(self,rules,T,exact):
        caps=tuple(max([1]+[a[i] for a,b in rules]) for i in range(self.n))
        machine=Normalizer(self.n,T.bit_count(),rules,caps,weights(self.n,rules),
                           emit(self.output),exact)
        self.verify_rules(machine,T)
        return machine

    def verify_rules(self,machine,T):
        """Symbolic checks on unbounded sets. Reject an invalid certificate."""
        if self.collision(T) is not None or T.bit_count()!=machine.q:
            raise ValueError("Invalid lower witness")
        blocked=self.nat.subtract(self.nat)
        for a,b in machine.rules:
            test=relation(self.X,self.Y,[f"{x}={v}" for x,v in zip(self.X+self.Y,a+b,strict=True)])
            if not test.is_subset(self.lower):
                raise ValueError("Invalid directed rule")
            upper=space(self.X,[f"{x}>={v}" for x,v in zip(self.X,a,strict=True)])
            blocked=blocked.union(upper)
        q=maximum_free(self.n,[support(a) if machine.exact else support(a)|support(b)
                               for a,b in machine.rules]).bit_count()
        if q!=machine.q or any(not below(a,machine.caps) for a,b in machine.rules):
            raise ValueError("Incorrect packing dimension")
        if machine.exact and not blocked.is_equal(self.lower.domain()):
            raise ValueError("Missing or extraneous reductions")


def saturated_basis(span,n):
    """Integral generators of span_Q(span) intersect Z^n via successive minima.

    At step j restrict earlier coordinates to zero. The projection to
    coordinate j is a subgroup of Z and has a unique positive generator
    if nonzero. Lift it arbitrarily and continue with the kernel.
    """
    X=names(n,"d")
    free=space(X,[form(row,X)+"=0" for row in orthogonal(span,n)])
    out=[]
    for j in range(n):
        part=free.lower_bound_val(D.set,j,val(1))
        if not part.is_empty():
            low=part.dim_min_val(j)
            out.append(point(part.fix_val(D.set,j,low).sample_point(),n))
        free=free.fix_val(D.set,j,val(0))
    return tuple(out)

def geometry(moves,n,S):
    X=names(n,"d")
    witnesses=[]
    while True:
        equations=orthogonal(witnesses,n)
        span=space(X,[form(row,X)+"=0" for row in equations])
        unseen=moves.subtract(span)
        if unseen.is_empty():
            break
        witnesses.append(point(unseen.sample_point(),n))
        if len(witnesses)>n:
            raise ArithmeticError("No progress in span extraction")
    annihilator=basis([tuple(a if S>>j&1 else 0 for j,a in enumerate(row))
                       for row in equations],n)
    if len(annihilator)+len(witnesses)!=S.bit_count():
        raise ArithmeticError("Invalid face dimension")
    generators=saturated_basis(witnesses,n)
    orders=[]
    for v in generators:
        line=relation(("t",),X,["t>0"]+[f"{x}={a}*t" for x,a in zip(X,v,strict=True)])
        order=line.intersect_range(moves).domain().dim_min_val(0)
        orders.append(num(order))
    return annihilator,tuple(witnesses),tuple(zip(generators,orders,strict=True))

def linear_combination(rows,v,n):
    """Produce rational coefficients or reject a failed factorization."""
    A,piv=echelon([list(row)+list(unit(len(rows),i)) for i,row in enumerate(rows)],n)
    coeff=tuple(sum(v[p]*A[i][n+j] for i,p in enumerate(piv)) for j in range(len(rows)))
    if any(dot(coeff,tuple(t[j] for t in rows))!=v[j] for j in range(n)):
        raise ArithmeticError("Transition does not factor on its source face")
    return coeff

class Family:
    """Compile the whole feasible family of fixed rational linear maps.

    'modulus' is least for the sound-policy definition. The least threshold
    is computed at that modulus. No minimum rational rank solver is used.
    """
    def __init__(self,query):
        self.query=query
        n=self.n=query.n
        self.ann={}
        self.witnesses={}
        self.orders={}
        self.q=0
        self.modulus=1
        for S in range(1<<n):
            F=query.face(S)
            moves=query.eq.intersect_domain(F).intersect_range(F).deltas().coalesce()
            rows,pairs,orders=geometry(moves,n,S)
            self.ann[S]=rows
            self.witnesses[S]=pairs
            self.orders[S]=orders
            self.q=max(self.q,len(rows))
            self.modulus=lcm(self.modulus,*(d for _,d in orders))
        self.threshold=self.least_threshold(self.modulus)

    def least_threshold(self,m):
        if type(m)!=int or m<=0 or m%self.modulus:
            raise ValueError("Modulus fails the integral direction test")
        X,Y=self.query.X,self.query.Y
        B=0
        for S,rows in self.ann.items():
            if not S:
                continue
            checks=["b>=0"]
            for j,(x,y) in enumerate(zip(X,Y,strict=True)):
                if S>>j&1:
                    checks.extend((f"{x}>=b",f"{y}>=b",f"({x}-{y}) mod {m}=0"))
                else:
                    checks.append(f"{x}=0 and {y}=0")
            checks.extend(form(a,X)+"="+form(a,Y) for a in rows)
            failures=relation(("b",),wrap(X,Y),checks).intersect_range(self.query.bad.wrap()).domain()
            if not failures.is_empty():
                B=max(B,num(failures.dim_max_val(0))+1)
        return B

    def table(self):
        """Fewest rows preserving every face space, including proper restrictions."""
        n=self.n
        out=[]
        for S in sorted(self.ann,key=int.bit_count,reverse=True):
            # Immediate supersets suffice by transitivity of restriction.
            inherited=[tuple(a if S>>j&1 else 0 for j,a in enumerate(row))
                       for i in range(n) if not S>>i&1
                       for row in self.ann[S|(1<<i)]]
            current=basis(inherited,n)
            for row in self.ann[S]:
                larger=basis(current+(row,),n)
                if len(larger)>len(current):
                    out.append(tuple(a if S>>j&1 else None for j,a in enumerate(row)))
                    current=larger
            if current!=basis(self.ann[S],n):
                raise ArithmeticError("Inconsistent projected row spaces")
        return tuple(out)

    def obstruction(self,A):
        """Return a supported kernel vector and a score detecting it."""
        if any(len(a)!=self.n for a in A):
            raise ValueError("Wrong number of columns")
        for S,rows in self.ann.items():
            off=[unit(self.n,j) for j in range(self.n) if not S>>j&1]
            for v in orthogonal(list(A)+off,self.n):
                for score in rows:
                    if dot(score,v):
                        return S,v,score
        return None

    def fixed(self,A):
        # Multiply each rational row by a positive denominator for integer storage.
        integer=[]
        for row in A:
            if any(type(x) not in (int,Q) for x in row):
                raise ValueError("Use exact integer or Fraction coefficients")
            d=lcm(*(Q(x).denominator for x in row))
            integer.append(tuple(int(d*x) for x in row))
        M=tuple(integer)
        obstruction=self.obstruction(M)
        if obstruction:
            raise ValueError("Not admissible",obstruction)
        return self._build({0:M},{},len(M),True)

    def adaptive(self):
        n=self.n
        maps={S:rows+((0,)*n,)*(self.q-len(rows)) for S,rows in self.ann.items()}
        changes={}
        for S,rows in maps.items():
            for i in range(n):
                if S>>i&1:
                    continue
                T=S|(1<<i)
                targets=[tuple(a if S>>j&1 else 0 for j,a in enumerate(v)) for v in maps[T]]
                changes[S,T]=tuple(linear_combination(rows,v,n) for v in targets)
        return self._build(maps,changes,self.q,False)

    def _build(self,maps,changes,k,fixed):
        B,m,n=self.threshold,self.modulus,self.n
        X=self.query.X
        C,R,Z=names(n,"c"),names(n,"r"),names(k,"z")
        readers={}
        for S in self.ann:
            if B==0 and S!=(1<<n)-1:
                continue
            checks=[f"{r}={x} mod {m}" for x,r in zip(X,R,strict=True)]
            for i,(x,c) in enumerate(zip(X,C,strict=True)):
                checks.append(f"{x}>={B} and {c}={B}" if S>>i&1 else f"{x}<{B} and {c}={x}")
            rows=maps[0 if fixed else S]
            for z,row in zip(Z,rows,strict=True):
                # Adaptive rows are zero outside the face and see only excess.
                offset=0 if fixed else B*sum(row)
                checks.append(z+"="+form(row,X)+f"-({offset})")
            enc=relation(X,C+R+Z,checks).intersect_domain(self.query.nat)
            dec=enc.reverse().apply_range(self.query.output).coalesce()
            if not dec.is_single_valued() or not dec.domain().is_equal(enc.range()):
                raise ArithmeticError("Failed decoder certificate")
            readers[S]=emit(dec)
        return RegisterMachine(n,k,B,m,maps,changes,readers,fixed)


def boolean_table(table,n,*,preserve_profile=False):
    """Return a one-bit query and the pivot indices for extend_map.

    Entries are exact rationals, with None for a blank. Input coordinates
    are the n ordinary letters, then one marker per nonzero row. With
    preserve_profile=True, a final selector makes row feasibility observable
    even for zero-only rows. In that case the original table may have n=0.
    """
    if type(n)!=int or n<0 or (not n and not preserve_profile):
        raise ValueError("Expected nonnegative column count and nonempty output alphabet")
    rows=[]
    pivot=[]
    domains=[]
    for a in table:
        a=tuple(a)
        if len(a)!=n or any(x is not None and type(x) not in (int,Q) for x in a):
            raise ValueError("Expected a rectangular rational partial matrix")
        domains.append(tuple(j for j,x in enumerate(a) if x is None))
        if not any(a):
            continue
        pivot.append(next(j for j,x in enumerate(a) if x))
        rows.append((integer_ray([x or 0 for x in a]),domains[-1]))
    X=names(n,"x")
    T=names(len(rows),"t")
    cases=[]
    for i,(row,blanks) in enumerate(rows):
        mask=[f"{t}=0" for j,t in enumerate(T) if j!=i]
        mask.extend(f"{X[j]}=0" for j in blanks)
        mask.extend([f"{T[i]}>0",form(row,X)+f">({row[pivot[i]]}*{T[i]})"])
        cases.append("("+" and ".join(mask)+")")
    win="("+(" or ".join(cases) or "false")+")"
    inputs=X+T
    if preserve_profile:
        inputs+=("s",)
        tests=["(s=0 and "+win+")"]
        for i,blanks in enumerate(domains,1):
            mask=[f"s={i}"]+[f"{t}=0" for t in T]+[f"{X[j]}=0" for j in blanks]
            tests.append("("+" and ".join(mask)+")")
        win="("+" or ".join(tests)+")"
    graph=relation(inputs,("answer",),[f"(answer=1 and {win}) or (answer=0 and not {win})"])
    return Query(graph),tuple(pivot)

def extend_map(A,pivots,*,preserve_profile=False):
    """Lift each fixed row in the same coordinate order as boolean_table."""
    extra=(0,) if preserve_profile else ()
    return tuple(tuple(row)+tuple(-row[j] for j in pivots)+extra for row in A)

def main():
    from argparse import ArgumentParser
    from json import dumps,loads
    from count_runtime import serialize
    parser=ArgumentParser(description="Compile a Presburger count query to a standalone JSON program.")
    parser.add_argument("query",help="An ISL map with one output tuple for every natural input tuple")
    parser.add_argument("--backend",default="adaptive",
                        choices=("complete","sparse","adaptive","fixed","inspect"))
    parser.add_argument("--rows",help='Fixed matrix in JSON, e.g. [[1,-1]] or [["2/3","-2/3"]]')
    args=parser.parse_args()
    if (args.backend=="fixed")!=(args.rows is not None):
        parser.error("Specify --rows exactly for --backend fixed")
    query=Query(args.query)
    if args.backend=="complete":
        program=query.complete()
    elif args.backend=="sparse":
        program=query.sparse()
    else:
        g=Family(query)
        if args.backend=="inspect":
            print(dumps(dict(q=g.q,modulus=g.modulus,threshold=g.threshold,table=g.table()),indent=2))
            return
        if args.backend=="adaptive":
            program=g.adaptive()
        else:
            raw=loads(args.rows)
            if not isinstance(raw,list) or not all(isinstance(row,list) and
                    all(type(x) in (int,str) for x in row) for row in raw):
                parser.error("Use an array of integer or exact rational rows")
            try:
                program=g.fixed([[Q(x) for x in row] for row in raw])
            except (ValueError,ZeroDivisionError) as e:
                parser.error(str(e))
    print(serialize(program))

if __name__=="__main__":
    main()
