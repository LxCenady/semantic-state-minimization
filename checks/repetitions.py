"""Exact finite checks of prefix balances and a shared quadratic basis (stdlib)."""
from collections import deque
from itertools import combinations, permutations, product
from random import Random
import json


def adjacent(word, a, b):
    return all((x != a or (i+1 < len(word) and word[i+1] == b)) and
               (x != b or (i > 0 and word[i-1] == a))
               for i,x in enumerate(word))


def balance(labels, active, a, b, binary=False):
    c = 0
    for label, v in zip(labels, active, strict=True):
        c += v * ((label == a) - (label == b))
        if binary:
            c &= 1
        if v * (c - (label == a)):
            return False
    return c == 0


def add(basis, bits):
    """Eliminate over GF(2). One Python integer encodes an entire row."""
    while bits:
        j = bits.bit_length()-1
        if j not in basis:
            basis[j] = bits
            return True
        bits ^= basis[j]
    return False


def features(values):
    terms = list(values) + [x*y for x,y in combinations(values,2)]
    return sum(1<<j for j,x in enumerate(terms) if x)


ALL = ((0,0,1),)


def state_bits(dfas,state,p):
    """Single and pair one-hots, with all-zero local states omitted.

    A constant per protocol state recovers each omitted zero indicator.
    """
    bits = 1
    offset = 1
    for d,s in zip(dfas,state,strict=True):
        if s:
            bits |= 1 << (offset+s-1)
        offset += len(d)-1
    for i,j in combinations(range(len(dfas)),2):
        width = len(dfas[j])-1
        if state[i] and state[j]:
            bits |= 1 << (offset+(state[i]-1)*width+state[j]-1)
        offset += (len(dfas[i])-1)*width
    return bits << (p*offset)


def run_basis(dfas,protocol=ALL):
    # Input consists of binary DFAs, each starting in state 0.
    # A DFA is a list of triples (next_0, next_1, accepting).
    queue = deque([(tuple(0 for _ in dfas), 0, "")])
    full, small, output = {}, {}, []
    while queue:
        state, p, w = queue.popleft()
        if not add(full,state_bits(dfas,state,p)):
            continue
        bit = tuple(d[s][2] for d,s in zip(dfas,state))
        if protocol[p][2] and add(small, features(bit)):
            output.append((w,bit))
        # Rejected prefixes can have accepted extensions.
        for c in range(2):
            queue.append((tuple(d[s][c] for d,s in zip(dfas,state)),protocol[p][c],w+str(c)))
    return len(full),output


def direct_masks(dfas,protocol=ALL):
    machines = [*dfas,protocol]
    todo = [tuple(0 for _ in machines)]
    seen, masks = set(), set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        if protocol[state[-1]][2]:
            masks.add(tuple(d[s][2] for d,s in zip(dfas,state[:-1],strict=True)))
        for c in range(2):
            todo.append(tuple(d[s][c] for d,s in zip(machines,state,strict=True)))
    return masks


def evaluate(machine,word):
    state=0
    for letter in word:
        state=machine[state][int(letter)]
    return machine[state][2]


def compare(dfas,protocol=ALL):
    d,witnesses = run_basis(dfas,protocol)
    masks = direct_masks(dfas,protocol)
    # Check the entire projected span, including activity, not just edge answers.
    span={}
    for w,mask in witnesses:
        assert len(w)<d and evaluate(protocol,w)
        assert tuple(evaluate(m,w) for m in dfas)==mask and mask in masks
        assert add(span,features(mask))
    assert all(not add(span,features(mask)) for mask in masks)
    tests=positive=vacuous=0
    for perm in permutations(range(len(dfas))):
        for labels in product("ax_",repeat=len(dfas)):
            words=[[t for i,t in zip(perm,labels) if mask[i] and t!="_"] for mask in masks]
            selected=[[mask[i] if t!="_" else 0 for i,t in zip(perm,labels)] for _,mask in witnesses]
            active=set().union(*words)
            assert active=={t for row in selected for t,v in zip(labels,row) if v}
            for a,b in product("ax",repeat=2):
                expected=all(adjacent(word,a,b) for word in words)
                assert expected==all(balance(labels,row,a,b,True) for row in selected)
                positive += int(expected and a in active and b in active)
                vacuous += int(expected and a not in active and b not in active)
                tests+=1
    return dict(state_basis=d,masks=len(masks),witnesses=len(witnesses),tests=tests,
                active_true=positive,vacuous_true=vacuous,false=tests-positive-vacuous)


def aliases():
    # The last two bits 00,01,10,11 enable AB--, --AB, ABAB, ABAB.
    protocol=[(1,1,0),(2,2,0),(2,2,1)]  # length >= 2
    left=[(2*i%4,(2*i+1)%4,int(i!=1)) for i in range(4)]
    right=[(2*i%4,(2*i+1)%4,int(i!=0)) for i in range(4)]
    machines=[left,left,right,right]
    masks=direct_masks(machines,protocol)
    assert masks=={(1,1,0,0),(0,0,1,1),(1,1,1,1)}
    assert all(adjacent([t for t,v in zip("axax",m) if v],"a","x") for m in masks)
    result=compare(machines,protocol)
    assert result["active_true"]>0
    return result


def random_cases(seed=19073,count=64):
    rng=Random(seed)
    def machine(q):
        return [(rng.randrange(q),rng.randrange(q),rng.randrange(2)) for _ in range(q)]
    totals=dict.fromkeys(["tests","active_true","vacuous_true","false"],0)
    empty=rescued=0
    for i in range(count):
        machines=[machine(rng.randint(1,4)) for _ in range(3+i%2)]
        if i%4==0:
            machines[1]=machines[0]
        protocol=machine(rng.randint(2,4))
        result=compare(machines,protocol)
        for key in totals:
            totals[key]+=result[key]
        empty+=int(not result["masks"])
        rescued+=int(not protocol[0][2] and result["witnesses"]>0)
    assert rescued and totals["active_true"] and totals["false"]
    return dict(seed=seed,instances=count,empty_domains=empty,
                rejected_start_with_nonzero_witness=rescued,**totals)


def fixed_labels(m,r):
    groups=[[2*i,2*i+1] for i in range(m)]+[[2*m+j] for j in range(r)]
    pairs=[(i,j) for i,j in combinations(range(len(groups)),2) if i<m]
    rows=[set(groups[i]+groups[j]) for i,j in pairs]
    for target,(i,j) in enumerate(pairs):
        a,b=groups[i]
        prefix=[a,groups[j][0],b]
        order=prefix+[x for x in range(2*m+r) if x not in prefix]
        bad=[p for p,row in enumerate(rows) if not adjacent([x for x in order if x in row],a,b)]
        assert bad==[target]
    return dict(slots=2*m+r,indispensable=len(rows))


def groups_lower(r,m):
    # Coordinate 0 in each group is its default.
    assert r >= 2 and r%2 == 0 and m >= 2
    groups=[[(i,j) for j in range(m+1)] for i in range(r)]
    rows=[]
    for i,j in combinations(range(r),2):
        for u,v in product(range(1,m+1),repeat=2):
            row=[(k,0) for k in range(r)]
            row[i],row[j]=(i,u),(j,v)
            rows.append(set(row))
    for target,row in enumerate(rows):
        a,b=sorted(x for x in row if x[1])
        i,j=a[0],b[0]
        rest=[k for k in range(r) if k not in (i,j)]
        order=([x for x in groups[i] if x!=a]+[b,a]+[x for x in groups[j] if x!=b]
               +[x for k in rest for x in groups[k]])
        label=dict(zip([i,j,*rest],"ab"*(r//2),strict=True))
        words=["".join(label[x[0]] for x in order if x in other) for other in rows]
        assert words[target]=="ba"+"ab"*(r//2-1)
        bad=[p for p,word in enumerate(words) if not adjacent(word,"a","b")]
        assert bad==[target]
    return dict(slots=r*(m+1),groups=r,ordinary_per_group=m,indispensable=len(rows))


if __name__=="__main__":
    assert __debug__
    count=0
    for n in range(8):
        for seq in product("abc_",repeat=n):
            bits=[s!="_" for s in seq]
            word=[s for s in seq if s!="_"]
            for a,b in product("abc",repeat=2):
                assert balance(seq,bits,a,b)==balance(seq,bits,a,b,True)==adjacent(word,a,b)
                count+=1
    shift=[[(0,1,0),(0,1,1)]]
    for k in range(2,5):
        shift.append([((2*i)%(2**k),(2*i+1)%(2**k),int(i>=2**(k-1))) for i in range(2**k)])
    print(json.dumps(dict(balance_checks=count,binary_shifts=compare(shift),aliases=aliases(),
                          random_cases=random_cases(),fixed_labels=fixed_labels(8,8),
                          group_construction=groups_lower(6,4)),indent=2))
