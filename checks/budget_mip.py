"""Optional full-vocabulary oracle. Python 3.12, highspy==1.16.1.

No designated tokens, forced center pairs, or graph constraints enter the MILP.
Every substring is admissible. Integer objectives are checked again by row DP.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
import json
from random import Random
import sys

import highspy
from budget import instance, independent, price, savings, symbols, words, witness


def optimum(rows, cap, rule, rebate):
    cap, rebate = Fraction(cap), Fraction(rebate)
    all_words = sorted(words(rows))
    letters = symbols(rows)
    solver = highspy.Highs()
    solver.silent()
    for key, value in (("threads", 1), ("parallel", "off"), ("random_seed", 0),
                       ("mip_rel_gap", 0.0), ("mip_abs_gap", 0.0)):
        assert solver.setOptionValue(key, value) == highspy.HighsStatus.kOk
    y = {w: solver.addBinary() for w in all_words}
    drop = {v: solver.addBinary() for v in sorted(letters)} if rebate else {}
    fee = solver.qsum((1 if rule == "count" else len(w))*y[w] for w in all_words)
    assert (cap * rebate.denominator).denominator == 1
    solver.addConstr(rebate.denominator*fee - rebate.numerator*solver.qsum(drop.values())
                     <= int(cap * rebate.denominator))
    objective = []
    for row in rows:
        cover = [[] for _ in row]
        for i in range(len(row)):
            for j in range(i+2,len(row)+1):
                occ = solver.addBinary()
                solver.addConstr(occ <= y[row[i:j]])
                objective.append((j-i-1)*occ)
                for p in range(i,j):
                    cover[p].append(occ)
        for c, terms in zip(row,cover,strict=True):
            if terms:
                solver.addConstr(solver.qsum(terms) <= 1)
            if drop:
                solver.addConstr(solver.qsum(terms) >= drop[(c,)])
    solver.maximize(solver.qsum(objective))
    assert solver.getModelStatus() == highspy.HighsModelStatus.kOptimal
    gain = round(solver.getObjectiveValue())
    assert abs(gain - solver.getObjectiveValue()) < 1e-6
    assert abs(gain - solver.getInfo().mip_dual_bound) < 1e-6
    D = letters.difference(v for v, t in drop.items() if solver.val(t) > 0.5)
    D.update(w for w in all_words if solver.val(y[w]) > 0.5)
    assert savings(rows,D) == gain
    return gain, D


def cases(limit, extra):
    for n in range(1,limit+1):
        pairs = list(combinations(range(n),2))
        for mask in range(1 << len(pairs)):
            edges = tuple(e for i,e in enumerate(pairs) if mask >> i & 1)
            for h in range(1,n+1):
                yield n, edges, h
    rng = Random(773)
    for _ in range(extra):
        n = rng.randint(max(limit+1,5),max(limit+3,7))
        pairs = list(combinations(range(n),2))
        edges = tuple(e for e in pairs if rng.randrange(2))
        yield n, edges, rng.randint(1,n)


def check(limit, extra):
    log = []
    rules = (("count", 0), ("length", 0), ("length", 1), ("length", Fraction(1,7)))
    for idx, (n, edges, h) in enumerate(cases(limit, extra)):
        good = independent(n,edges,h)
        row = dict(n=n, edges=edges, h=h, yes=good is not None, results=[])
        for cost, rebate in rules:
            ins = instance(n,edges,h,cost,rebate)
            if good:
                own = witness(ins, good)
                assert price(ins, own) == ins.cap and savings(ins.rows, own) == ins.goal
            gain, D = optimum(ins.rows, ins.cap, cost, rebate)
            assert price(ins,D) <= ins.cap
            assert (gain >= ins.goal) == (good is not None) and gain <= ins.goal
            if gain == ins.goal:
                used = {w for w in D if len(w) >= 2}
                selection = [i for i,group in enumerate(ins.blocks) if set(group) <= used]
                assert len(selection) == h
                assert not any(a in selection and b in selection for a,b in edges)
                assert witness(ins, selection) == D
            row["results"].append([ins.goal, gain])
        log.append(row)
        if (idx+1) % 20 == 0:
            print(f"{len(log)*len(rules)} checks",file=sys.stderr,flush=True)
    return dict(highs=highspy.Highs().version(), rules=[[k,str(r)] for k,r in rules],
                max_exhaustive_n=limit, random_extra=extra, seed=773,
                total=len(log)*len(rules), yes=sum(r["yes"] for r in log)*len(rules),
                fields=["goal","optimum"], cases=log)


if __name__ == "__main__":
    assert __debug__
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=4)
    parser.add_argument("--extra", type=int, default=12)
    args = parser.parse_args()
    print(json.dumps(check(args.limit,args.extra),separators=(",",":")))
