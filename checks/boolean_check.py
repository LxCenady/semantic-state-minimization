"""Cross-check both one-bit encodings, including unbounded ordinary histories."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import lcm
import json
import subprocess

from count_compile import boolean_table, extend_map, Family, emit, relation
from count_runtime import serialize, deserialize


# Ordinary column count is explicit, so empty input tables are unambiguous.
CASES = [
    (0, ()), (0, ((),)), (2, ()), (2, ((None,None),)),
    (2, ((0,None),)), (2, ((0,0),)),
    (2, ((1,None),(0,1))),
    (2, ((1,None),(None,-2))),
    (2, ((Q(1,3),None),(0,-5))),
    (2, ((1,2),(2,4))),
    (2, ((1,2),(3,4))),
    (2, ((-2,1),(None,1))),
    (2, ((None,0),(Q(-1,7),Q(3,5)))),
    (2, ((1,0),(None,None),(0,None),(1,0))),
    (3, ((1,None,None),(0,1,None),(0,0,1))),
]


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def future_test(query, n, table, full):
    """Compare two complete Presburger relations on unbounded prefix counts."""
    old = query.face((1 << n)-1)
    actual = query.eq.intersect_domain(old).intersect_range(old)
    X, Y = query.X, query.Y
    conditions = []
    for row in table:
        if not full and not any(row):
            continue
        def domain(names):
            return "(" + (" and ".join(f"{names[i]}=0" for i,a in enumerate(row)
                                       if a is None) or "true") + ")"
        left, right = domain(X), domain(Y)
        den = lcm(*(Q(a).denominator for a in row if a))
        diff = "+".join(f"({int(den*a)}*({X[i]}-{Y[i]}))" for i,a in enumerate(row)
                        if a) or "0"
        conditions.append(f"((not {left} and not {right}) or ({left} and {right} and {diff}=0))")
    expected = relation(X,Y,conditions).intersect_domain(old).intersect_range(old)
    check(expected.is_equal(actual), (table, full, "suffix equivalence", expected, actual))


def direct(table, n, v, full):
    """Evaluate exact fractions directly with no clearing or relational operations."""
    x = v[:n]
    marks = v[n:-1] if full else v[n:]
    def feasible(row):
        return all(not x[i] or a is not None for i,a in enumerate(row))
    if full and v[-1]:
        return v[-1] <= len(table) and not any(marks) and feasible(table[v[-1]-1])
    if sum(t>0 for t in marks)!=1:
        return False
    j = next(i for i,t in enumerate(marks) if t)
    row = [r for r in table if any(r)][j]
    score = sum(a*x[i] for i,a in enumerate(row) if a)
    return feasible(row) and score > next(a for a in row if a)*marks[j]


def vectors(n, live, m, full):
    # Little-endian ternary counts, selector varied more slowly.
    for s in range(m+2 if full else 1):
        for v in product(range(3),repeat=n+live):
            yield v[::-1]+((s,) if full else ())


def run_case(i, n, table, full):
    q, pivots = boolean_table(table,n,preserve_profile=full)
    live = sum(bool(any(row)) for row in table)
    check(q.n==n+live+full,(i,"size"))
    future_test(q,n,table,full)
    read = emit(q.output)
    bits = []
    for x in vectors(n,live,len(table),full):
        b = int(direct(table,n,x,full))
        check(read(x)==(b,), (i,full,x,"bit"))
        bits.append(str(b))
    return q,pivots,"".join(bits)


def compare_families(i,n,table,thin,full,pivots):
    g,h = Family(thin),Family(full)
    check(g.q==h.q and g.n+1==h.n,(i,"degree"))
    for S,rows in g.ann.items():
        check(h.ann[S]==tuple(row+(0,) for row in rows), (i,"old",S))
        check(not h.ann[S|(1<<g.n)], (i,"selector",S))
    # Change the selector column even when the proposed ordinary map fails.
    tested = 0
    for row in product((-1,0,1),repeat=n):
        (a,) = extend_map((row,),pivots)
        check(extend_map((row,),pivots,preserve_profile=True)==(a+(0,),),(i,"lift"))
        baseline = g.obstruction((a,)) is None
        for b in (-3,0,5):
            check((h.obstruction((a+(b,),)) is None)==baseline, (i,row,b))
            tested += 1
    return tested,len(h.ann)


def machines(n,table):
    q,pivots = boolean_table(table,n,preserve_profile=True)
    g = Family(q)
    A = tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
    lifted = extend_map(A,pivots,preserve_profile=True)
    programs = [q.complete(),q.sparse(),g.adaptive(),g.fixed(lifted)]
    states = 0
    for m in programs:
        v = deserialize(serialize(m))
        for length in range(5):
            for w in product(range(q.n),repeat=length):
                x = tuple(w.count(j) for j in range(q.n))
                s = v.start()
                for j in w:
                    s = v.step(s,j)
                check(v.read(s)==(int(direct(table,n,x,True)),), (table,w,"machine"))
                states += 1
    return states

def compare_lean(exe, traces):
    """Generate literals only. The answers come from the same definitions as the proofs."""
    source = """import BooleanProfile
open SSM.BooleanTable SSM.Semantic SSM.FixedMatrix
def replay (n : Nat) (a : List (List (Option ℚ))) (full : Bool) : String :=
  let p : Table a.length n := fun i j => ((a.get i)[j.val]?).join
  let rad := 3^(size p)
  if full then
    String.mk ((List.range (rad * (a.length+2))).map fun r =>
      let x := fun j : Fin (size p) => (r / (3^j.val)) % 3
      if fullBit p (SSM.Selector.plug x (r / rad)) then '1' else '0')
  else
    String.mk ((List.range rad).map fun r =>
      if bit p (fun j => (r / (3^j.val)) % 3) then '1' else '0')
"""
    def literal(a):
        if a is None:
            return "none"
        a = Q(a)
        return f"some (({a.numerator}:ℚ)/{a.denominator})"
    for n,table in CASES:
        rows = ["["+",".join(map(literal,row))+"]" for row in table]
        for full in (False,True) if n else (True,):
            source+=f'#eval replay {n} [{",".join(rows)}] {str(full).lower()}\n'
    proc = subprocess.run([exe,"--stdin"],input=source,capture_output=True,text=True)
    if proc.returncode or proc.stderr:
        raise RuntimeError(proc.stdout[:1500]+proc.stderr)
    results = [json.loads(line) for line in proc.stdout.splitlines()]
    for i,(expected,actual) in enumerate(zip(traces,results,strict=True)):
        check(len(actual)==len(expected),(i,"Lean trace length"))
        for j,(a,b) in enumerate(zip(actual,expected,strict=True)):
            check(a==b,(i,j,"Lean/Python bit mismatch"))

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compare-lean", help="Lean binary with BooleanProfile on LEAN_PATH")
    args = parser.parse_args()
    traces = []
    maps, faces = 0,0
    for i,(n,table) in enumerate(CASES):
        if n:
            thin, pivots, trace = run_case(i,n,table,False)
            traces.append(trace)
        full, more, trace = run_case(i,n,table,True)
        traces.append(trace)
        if n:
            check(pivots==more,(i,"pivots"))
            tests, checked = compare_families(i,n,table,thin,full,pivots)
            maps += tests
            faces += checked
    programs = sum(machines(*CASES[i]) for i in (0,1,4,6,12))
    if args.compare_lean:
        compare_lean(args.compare_lean,traces)
    print(json.dumps(dict(tables=len(CASES),unbounded_relations=len(traces),
                          output_bits=sum(map(len,traces)),ones=sum(s.count("1") for s in traces),
                          checked_faces=faces,selector_column_tests=maps,
                          machine_word_checks=programs),indent=2))


if __name__=="__main__":
    main()
