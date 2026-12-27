"""Exact interaction arity for injectively relabeled dictionary templates.

Entry indices are the decision coordinates. Every letter remains free.
A contribution may inspect whole entries on a fixed subset of indices.
"""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
import json
import random

from budget import savings, symbols


def gain(template):
    @lru_cache(None)
    def g(w):
        if not w:
            return 0
        return max([g(w[:-1])] + [g(w[:-len(v)])+len(v)-1 for v in template
                                  if w[-len(v):] == v])
    return g


def interaction(g,w):
    if len(w) < 2:
        return 0
    return g(w)-g(w[:-1])-g(w[1:])+g(w[1:-1])


def minimum_cover(template, required):
    required = set(required)
    for k in range(len(template)+1):
        for ids in combinations(range(len(template)), k):
            if required <= set().union(*(template[i] for i in ids)):
                return ids
    raise ValueError("Outside template alphabet")


def clusters(template, L):
    # A nonzero interaction has an occurrence crossing each internal cut.
    start = {v for v in template if len(v) <= L}
    seen, todo = set(start), deque(sorted(start))
    while todo:
        s = todo.popleft()
        yield s
        for v in template:
            for j in range(1,min(len(v)-1,len(s))+1):
                if len(s)+len(v)-j <= L and s[-j:] == v[:j]:
                    t = s + v[j:]
                    if t not in seen:
                        todo.append(t)
                        seen.add(t)


def compile_terms(template, L):
    assert len(set(template)) == len(template) and all(len(w)>=2 for w in template)
    g = gain(template)
    terms = []
    for s in clusters(template,L):
        coef = interaction(g,s)
        if coef:
            ids = minimum_cover(template,s)
            assert len(ids) <= (len(s)+1)//2
            terms.append((s,coef,ids))
    return sorted(terms,key=lambda term: (len(term[0]),term[0]))


def corpus_counts(rows):
    return Counter(row[i:j] for row in rows for i in range(len(row))
                   for j in range(i+2,len(row)+1))


def eval_terms(template, terms, counts, chosen):
    # Deliberately reconstruct each spelling from only its chosen coordinates.
    value = 0
    for s,coef,ids in terms:
        mapping = {}
        for i in ids:
            mapping.update(zip(template[i],chosen[i],strict=True))
        value += coef * counts[tuple(mapping[a] for a in s)]
    return value


def shape_ok(t,u):
    if any(len(v)!=len(w) for v,w in zip(t,u,strict=True)):
        return False
    a = sum(t,())
    b = sum(u,())
    return len(set(zip(a,b))) == len(set(a)) == len(set(b))


def pair_tables(template, terms, rows, domains):
    """Build unary and pair tables. A missing entry is infeasible."""
    counts = corpus_counts(rows)
    groups = defaultdict(list)
    for term in terms:
        if len(term[2]) > 2:
            raise ValueError("This template needs a higher-arity contribution")
        groups[term[2]].append(term)
    tables = {}
    for r in (1,2):
        for ids in combinations(range(len(template)),r):
            table = {}
            for choice in product(*(domains[i] for i in ids)):
                if shape_ok(tuple(template[i] for i in ids),choice):
                    table[choice] = eval_terms(template,groups[ids],counts,dict(zip(ids,choice)))
            tables[ids] = table
    return tables


def pair_value(tables, chosen):
    try:
        return sum(table[tuple(chosen[i] for i in ids)] for ids,table in tables.items())
    except KeyError:
        return None


def step(template, b, state, a):
    # Save the last b-1 symbols and gains for prefixes ending there.
    old, increments = state
    w = old+(a,)
    best = 0
    for v in template:
        if w[-len(v):] == v:
            best = max(best,len(v)-1-sum(increments[-(len(v)-1):]))
    return (w[-(b-1):], (increments+(best,))[-(b-1):]), best


def unbounded(template):
    """Find the exact arity over all input lengths and detect unbounded span."""
    alphabet = sorted(set().union(*template))
    b = max(map(len,template))
    empty = ((),())
    init = (empty,empty,frozenset(),False)
    first = {init: ()}
    graph = defaultdict(set)
    back = defaultdict(set)
    nonzero = set()
    best = (0,(),0)
    todo = deque([init])
    while todo:
        node = todo.popleft()
        full,tail,used,started = node
        for a in alphabet:
            x,d = step(template,b,full,a)
            y,e = step(template,b,tail,a) if started else (empty,0)
            nxt = (x,y,used | {a},True)
            graph[node].add(nxt)
            back[nxt].add(node)
            if nxt not in first:
                first[nxt] = first[node]+(a,)
                todo.append(nxt)
            if d != e:
                nonzero.add(nxt)
                size = len(minimum_cover(template,nxt[2]))
                if size > best[0]:
                    best = (size,first[node]+(a,),d-e)
    # The last two gain increments are part of the state for b>=2.
    live = set(nonzero)
    todo.extend(live)
    while todo:
        v = todo.popleft()
        for u in back[v] - live:
            live.add(u)
            todo.append(u)
    indegree = {v:len(back[v] & live) for v in live}
    todo.extend(v for v in live if not indegree[v])
    longest = {init:0}
    removed = 0
    while todo:
        u = todo.popleft()
        removed += 1
        for v in graph[u] & live:
            longest[v] = max(longest.get(v,0),longest[u]+1)
            indegree[v] -= 1
            if not indegree[v]:
                todo.append(v)
    span = None if removed < len(live) else max((longest[v] for v in nonzero),default=0)
    return dict(states=len(first),arity=best[0],witness=best[1],coefficient=best[2],span=span)


def bridge(r):
    # The decisions at even positions are shared by their incident bigrams.
    row = tuple(range(2*r-1))
    template = tuple(zip(row,row[1:]))
    terms = compile_terms(template,len(row))
    # Include a symmetric copy of every entry under each possible flip
    # on the odd (1-based) positions. All choices now occur in the data.
    def twin(a):
        return a if a%2 else a+2*r
    background = list(template)+[(twin(x),twin(y)) for x,y in template]
    data = background+[row]
    m = corpus_counts(data)
    arity = max(len(ids) for _,_,ids in terms)
    assert arity == r
    total = 0
    for bits in product((0,1), repeat=r):
        mapping = {a:a if a%2 or bits[a//2] else a+2*r for a in row}
        chosen = tuple(tuple(mapping[a] for a in v) for v in template)
        assert set(chosen) <= set(background)
        ans = savings(data,symbols(data) | set(chosen))
        assert ans == len(template)+sum(bits)-int(all(bits))
        assert ans == eval_terms(template,terms,m,chosen)
        total += (-1)**(r-sum(bits))*ans
    assert total == -1
    return [len(row),arity,total]


def verify_random():
    rng = random.Random(14057)
    cases = valid = bad = 0
    for _ in range(120):
        alphabet = tuple(range(rng.randint(2,5)))
        L = rng.randint(2,4)
        rows = [tuple(rng.choices(alphabet,k=rng.randint(1,L))) for _ in range(14)]
        choices = sorted({w[i:j] for w in rows for i in range(len(w))
                          for j in range(i+2,len(w)+1)})
        if not choices:
            continue
        t = tuple(rng.sample(choices,min(4,len(choices))))
        terms = compile_terms(t,L)
        # Every simultaneous permutation realizes the same equality shape.
        domains = []
        for w in t:
            opts = {w,tuple((a+1)%len(alphabet) for a in w)}
            opts.update(rng.sample(choices,min(len(choices),2)))
            domains.append(sorted(opts))
        tables = pair_tables(t,terms,rows,domains)
        for chosen in product(*domains):
            val = pair_value(tables,chosen)
            if shape_ok(t,chosen):
                direct = savings(rows,symbols(rows) | set(chosen))
                assert direct == val
                valid += 1
            else:
                assert val is None
                bad += 1
        cases += 1
    return dict(seed=14057, cases=cases, consistent=valid, excluded=bad)


def check_automata():
    templates = [(w,) for m in range(2,5) for w in product((0,1),repeat=m)]
    small = [w for j in range(2,4) for w in product((0,1),repeat=j)]
    templates.extend(combinations(small,2))
    templates.extend(combinations(small[:6],3))
    total_words = 0
    for t in templates:
        a = unbounded(t)
        g = gain(t)
        nonzero = {}
        for length in range(2,10):
            for s in product((0,1),repeat=length):
                h = interaction(g,s)
                if h:
                    nonzero[s] = h
                total_words += 1
        terms = compile_terms(t,9)
        assert {s:c for s,c,_ in terms} == nonzero
        assert a["coefficient"] == interaction(g,a["witness"])
        assert a["arity"] == len(minimum_cover(t,a["witness"]))
        assert a["arity"] >= max(len(ids) for _,_,ids in terms)
        if a["span"] is not None:
            assert max(map(len,nonzero)) <= a["span"]
            if a["span"] <= 9:
                assert a["span"] == max(map(len,nonzero))
                assert a["arity"] == max(len(ids) for _,_,ids in terms)
    examples = [((0,0),), ((0,1),(1,2)), ((0,1),(1,2),(2,3),(3,4)),
                ((0,1,2),(2,3,4)), ((0,1),(1,0))]
    sample = [dict(template=t, **unbounded(t)) for t in examples]
    assert [(a["arity"],a["span"]) for a in sample] == [
        (1,None),(2,3),(3,5),(2,5),(1,None)]
    return dict(templates=len(templates), checked_words=total_words, examples=sample)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(bridges=[bridge(r) for r in range(2,10)],
                          pairs=verify_random(), unbounded=check_automata()), indent=2))
