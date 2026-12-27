"""Bounded-degree tests for the first useful copy. Run python3 -B width.py."""
from collections import Counter
from itertools import combinations
import json
from random import Random

from synthesis import synthesize, search, stats
from threshold import formula


def count_digits(d, radix):
    # Endpoints emit on full, each intervening block emits on not full.
    machines = []
    for i in range(d + 1):
        endpoint = i in (0, d)
        def step(a, j):
            if a == radix or i > j:
                return a
            if i < j:
                return 0 if a == radix - 1 else radix
            return a + 1  # overflow goes to the absorbing sink
        machine = tuple((int((a == radix - 1) == endpoint),
                         *(step(a, j) for j in range(d + 1)))
                        for a in range(radix + 1))
        machines.extend([machine] * (1 if endpoint else 2))
    return machines


def check_counters():
    cases = []
    for d in range(1, 5):
        for radix in range(2, 6):
            machines = count_digits(d, radix)
            answer = synthesize(machines)
            assert answer["delta"] == d and answer["price"] == 2
            assert answer["edges"] == list(combinations(range(d + 1), 2))
            cost, i, j, p, q, word = answer["certificate"]
            assert (cost, i, j, p, q) == (2, 0, d, True, True)
            assert len(word) == radix ** (d + 1) - 1
            state = [0] * len(machines)
            for letter in word:
                state = [a[t][letter + 1] for a, t in zip(machines, state, strict=True)]
            assert all(t == radix - 1 for t in state)
            cases.append([d, radix, len(word)])
    return cases


def rows_for(d, budget, yes):
    # Index 0 is a hub. The payload has d+1 flags, from x to y.
    weights = [budget, 1] + [budget] * (d - 1) + [1]
    atoms = []
    start = 0
    for width in weights:
        atoms.append(tuple(range(start, start + width)))
        start += width
    target = 1 | (1 << d)
    rows = [atoms[0]] + [atoms[0] + atoms[j] for j in range(1, d + 1)]
    for mask in range(1 << (d + 1)):
        row = tuple(x for i, atom in enumerate(atoms[1:]) if (mask >> i) & 1 for x in atom)
        if mask != target:
            rows.append(row)
        # This extra copy makes even the proper marginal counts coincide.
        if ((mask ^ target).bit_count() % 2 == 0) == yes:
            rows.append(row)
    return atoms, rows


def check_projections():
    cases = checked = 0
    for d in range(1, 9):
        for k in (2, 3, 5):
            atoms, no = rows_for(d, k, False)
            _, yes = rows_for(d, k, True)
            assert formula(no)[0] == k + 1 and formula(yes)[0] == 2
            assert len(no) == len(yes)
            for rows in (no, yes):
                edges = set()
                for row in rows:
                    ids = [i for i, a in enumerate(atoms) if a[0] in row]
                    edges.update(zip(ids, ids[1:]))
                assert max(Counter(x for x, y in edges).values()) == d
            # Each selection of <=d original slots omits at least one payload atom.
            for atom in atoms[1:]:
                def project(rows):
                    return Counter(tuple(i for i in row if i not in atom) for row in rows)
                assert project(no) == project(yes)
                checked += 1
            cases += 1
    return dict(cases=cases, equal_marginals=checked)


def reduction(machines, budget):
    # One ordinary mode for DFA intersection, one fixed-size bitmap mode
    # (exclude exactly xy), and single-letter hub probes.
    m = len(machines)
    d = m + 1
    alphabet = len(machines[0][0]) - 1
    ordinary, bitmap, hub = alphabet, alphabet + 1, alphabet + 2
    letters = range(hub + d + 1)
    result = []
    for i in range(d + 2):
        inner = machines[i - 2] if 2 <= i <= d else None

        def transition(state, a):
            kind, t, bit, match = state
            if kind == "root":
                if a == ordinary:
                    return ("run", 0, False, False)
                if a == bitmap:
                    return ("mask", 0, False, True)
                if a >= hub:
                    return ("probe", 0, i == 0 or i == a - hub, False)
            elif kind == "run" and a < alphabet:
                return ("run", inner[t][a + 1] if inner else 0, False, False)
            elif kind == "mask" and t < d + 1 and a < 2:
                return ("mask", t + 1, bit or (i == t + 1 and a == 1),
                        match and a == int(t in (0, d)))
            return ("sink", 0, False, False)

        def emit(state):
            kind, t, bit, match = state
            if kind == "run":
                return not inner[t][0] if inner else i in (1, d + 1)
            if kind == "probe":
                return bit
            return kind == "mask" and t == d + 1 and not match and bit

        states = [("root", 0, False, False)]
        indices = {states[0]: 0}
        table = []
        for state in states:
            row = [int(emit(state))]
            for a in letters:
                nxt = transition(state, a)
                if nxt not in indices:
                    indices[nxt] = len(states)
                    states.append(nxt)
                row.append(indices[nxt])
            table.append(tuple(row))
        result.extend([tuple(table)] * (1 if i in (1, d + 1) else budget))
    return result


def check_reduction():
    rng = Random(104729)
    counts = Counter()
    for m in range(1, 6):
        for _ in range(24):
            source = []
            for _ in range(m):
                n = rng.randint(1, 4)
                source.append(tuple((rng.randrange(2), rng.randrange(n), rng.randrange(n))
                                    for _ in range(n)))
            yes = search(source, all, stats()) is not None
            for k in (2, 3):
                answer = synthesize(reduction(source, k))
                assert answer["delta"] == m + 1
                assert answer["price"] == (2 if yes else k + 1)
                assert [len(a) for a in answer["blocks"]] == [k, 1] + [k] * m + [1]
                assert ((1, m + 2) in answer["edges"]) == yes
                counts["yes" if yes else "no"] += 1
    return dict(seed=104729, **counts)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(counters_d_radix_length=check_counters(),
                          projections=check_projections(),
                          reduction=check_reduction()), indent=2))
