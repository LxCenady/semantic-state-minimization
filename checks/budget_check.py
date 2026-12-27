"""Independent exhaustive and seeded checks of the budget algorithms."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
import random

from budget import (forced_short, independent, instance, price, reclaimed_short,
                    savings, symbols, witness, words)


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items,k)


def test_reclaim():
    # Exhaust all row families from a four-letter order and all dictionaries
    # relevant to each family, including all feasible singleton omissions.
    universe = [(i,) for i in range(4)] + list(combinations(range(4),2))
    budgets = (0,1,2,3,4)
    rates = (Fraction(1),Fraction(1,3),Fraction(6,7))
    count = 0
    for rows in subsets(universe):
        gain = {v: 0 for v in product(rates,budgets)}
        singles = symbols(rows)
        mandatory = {w for w in rows if len(w)==1}
        nontrivial = sorted(words(rows))
        for chosen in subsets(nontrivial):
            for drop in subsets(sorted(singles-mandatory)):
                val = savings(rows,(singles-set(drop)) | set(chosen))
                if val is None:
                    continue
                for rate in rates:
                    fee = 2*len(chosen)-rate*len(drop)
                    for b in budgets:
                        if fee <= b:
                            gain[rate,b] = max(gain[rate,b],val)
        for (rate,b), expected in gain.items():
            best, picked = reclaimed_short(rows,b,rate)
            assert len(set(picked)) == len(picked)
            used_singles = {(v,) for w in rows if w not in picked for v in w}
            assert not (2*len(picked)-rate*len(singles-used_singles) > b)
            assert expected == best == savings(rows,used_singles | set(picked))
            count += 1
    stress = tuple((0,i) for i in range(1,5001))
    trace = {}
    best, chosen = reclaimed_short(stress,3,trace=trace)
    assert best == len(chosen) == 3 and trace["kept"] == 7
    return dict(checked=count, high_degree=trace)


def brute_forced(rows, bmax):
    # Direct DP over every feasible vocabulary, with no ranking or graph pruning.
    all_words = sorted(words(rows))
    baseline = symbols(rows)
    value = {(k,c): 0 for k in range(bmax+1) for c in ("length","count")}
    for size in range(1,bmax+1):
        for chosen in combinations(all_words,size):
            D = baseline | set(chosen)
            save = savings(rows,D)
            for cost,fee in (("count",size), ("length",sum(map(len,chosen)))):
                for k in range(fee,bmax+1):
                    value[k,cost] = max(value[k,cost],save)
    return value


def test_fixed():
    rng = random.Random(947)
    cases = prune = 0
    largest = 0
    for rep in range(100):
        # Includes repetitions, loops aa, and repeated occurrences in aaa.
        alphabet = rng.randrange(1,10)
        rows = [tuple(rng.randrange(alphabet) for _ in range(rng.randrange(1,4)))
                for _ in range(rng.randrange(1,14))]
        if rep % 2 == 0:
            rows.extend(rows[::2])
        expected = brute_forced(rows,3)
        # Separately check mixed costs for which two or three words fit.
        opt = words(rows)
        for b in (4,5,6):
            expected[b,"length"] = max(
                savings(rows,symbols(rows) | set(c))
                for r in range(min(b//2,len(opt))+1) for c in combinations(sorted(opt),r)
                if sum(map(len,c)) <= b)
        for (b,rule), oracle in expected.items():
            log = {}
            best, chosen = forced_short(rows,b,rule,trace=log)
            assert best == oracle == savings(rows, set(chosen) | symbols(rows))
            assert (len(chosen) if rule == "count" else sum(map(len,chosen))) <= b
            assert len(set(chosen)) == len(chosen)
            largest = max(largest, log["visits"])
            if b == 1 and rule == "count" and len(opt) > 6:
                prune += 1
            cases += 1
    return dict(seed=947, checked=cases, pruned_one_word_cases=prune,
                maximum_search_states=largest)


def test_gadgets():
    total = yes = local = 0
    for n in range(1,5):
        for edges in subsets(tuple(combinations(range(n),2))):
            for h in range(1,n+1):
                chosen = independent(n,edges,h)
                for c,r in (("count",0), ("length",0), ("length",1),
                            ("length",Fraction(1,7))):
                    t = instance(n,edges,h,c,r)
                    if chosen:
                        D = witness(t,chosen)
                        assert savings(t.rows,D)==t.goal and price(t,D)==t.cap
                        yes += 1
                    total += 1
    # Four-node paths have arbitrary activation masks. Enumerate all subsets
    # for both orientations; evaluate every row by its shortest segmentation.
    for edges in ((),((0,1),)):
        t = instance(2,edges,1,"count")
        for mask in product((0,1), repeat=8):
            D = symbols(t.rows) | set(t.middle)
            for j,take in enumerate(mask):
                if take:
                    D.add(t.blocks[j//4][j%4])
            bonus = sum(mask[i]*mask[i+1] for i in (0,1,2,4,5,6))
            conflict = len(edges)*mask[0]*mask[7]
            expected = 3*t.center_freq + t.scale*sum(mask) + bonus - conflict
            assert savings(t.rows,D) == expected
            local += 1
    return dict(graph_budget_instances=total, explicit_yes_witnesses=yes,
                path_masks=local)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(fixed=test_fixed(), reclaimed=test_reclaim(),
                          constructions=test_gadgets()),indent=2))
