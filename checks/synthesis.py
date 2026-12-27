"""Synthesize no-copy atoms and the smallest useful extra literal budget.
A local DFA is a tuple of states. Each state is (output_bit, next_0, ..., next_a).
All machines start at state zero. The sequence of machines fixes the slot order.
"""
from collections import deque
from functools import lru_cache
from random import Random
from threshold import formula
import json


def search(machines, on_visit, statistics):
    root=(0,)*len(machines)
    todo=deque([root])
    parent={root:None}
    stats=statistics
    stats["bfs"]+=1
    stats["max_arity"]=max(stats["max_arity"],len(machines))
    while todo:
        state=todo.popleft()
        stats["states_visited"]+=1
        items=[machine[s] for machine,s in zip(machines,state,strict=True)]
        mask=tuple(row[0] for row in items)
        if on_visit(mask):
            word=[]
            while parent[state] is not None:
                state,letter=parent[state]
                word.append(letter)
            return tuple(reversed(word))
        for a in range(1,len(items[0])):
            nxt=tuple(row[a] for row in items)
            if nxt not in parent:
                parent[nxt]=state,a-1
                todo.append(nxt)
    return None


def stats():
    return dict(bfs=0,max_arity=0,states_visited=0)


def synthesize(machines):
    # Identical transition tables are interchangeable for reachability tests.
    machines=tuple(machines)
    s=stats()

    @lru_cache(None)
    def support(a,b):
        masks=set()
        search((a,b),masks.add,s)
        return frozenset(masks)

    def together(x,y):
        return (1,1) in support(machines[x],machines[y])

    live=[i for i in range(len(machines)) if together(i,i)]
    groups=[]
    for i in live:
        for group in groups:
            j=group[0]
            if not ({(0,1),(1,0)} & support(machines[i],machines[j])):
                group.append(i)
                break
        else:
            groups.append([i])
    blocks=[]
    for group in groups:
        key=group[0]
        joining=False
        members=set(group)
        for i in live:
            if i in members:
                if not joining:
                    blocks.append([])
                blocks[-1].append(i)
                joining=True
            elif together(key,i):
                joining=False
    blocks.sort()
    rep=[block[0] for block in blocks]
    best=None
    edges=[]
    delta=0
    for i,x in enumerate(rep):
        successors=[]
        x_blocked=False
        for j in range(i+1,len(rep)):
            y=rep[j]
            pair=support(machines[x],machines[y])
            if (1,1) not in pair:
                continue
            target=(1,1)+(0,)*len(successors)
            word=search(tuple(machines[a] for a in [x,y]+successors),target.__eq__,s)
            if word is not None:
                p=(1,0) in pair or x_blocked
                q=(0,1) in pair or any(together(z,y) for z in rep[i+1:j])
                price=int(p)*len(blocks[i])+int(q)*len(blocks[j])
                assert price>0
                item=(price,i,j,p,q,word)
                edges.append((i,j))
                successors.append(y)
                if best is None or item<best:
                    best=item
            x_blocked=True
        delta=max(delta,len(successors))
    return dict(blocks=blocks,edges=edges,delta=delta,price=None if best is None else best[0],
                # (extra positions, atom ids, keep left/right singleton, witness input)
                certificate=best,stats=s)


def independent_test(m=40):
    # Letters 0..m-1 set persistent bits. The rest select a neighboring pair.
    # Slots in one atom have the same bit. A read displays the selected live bits.
    machines=[]
    for i in range(m):
        width=1+i%3
        states=[]
        for state in range(3): # unset, set-hidden, set-visible
            transitions=[]
            for a in range(2*m-1):
                bit=bool(state) or a==i
                show=a>=m and i in (a-m,a-m+1)
                transitions.append(int(bit)+int(bit and show))
            states.append((int(state==2),*transitions))
        machines.extend([tuple(states)]*width)
    ans=synthesize(machines)
    assert ans["edges"]==[(i,i+1) for i in range(m-1)]
    assert [len(b) for b in ans["blocks"]]==[1+i%3 for i in range(m)]
    assert ans["price"]==3 and ans["delta"]==1
    return dict(slots=len(machines),bits=m,reachable_lower_bound=2**m,atoms=len(ans["blocks"]),
                edges=len(ans["edges"]),delta=ans["delta"],price=ans["price"],
                certificate=ans["certificate"],statistics=ans["stats"])


def validate():
    rng=Random(1307)
    counts={}
    for _ in range(500):
        ms=[]
        for _ in range(rng.randrange(2,8)):
            n=rng.randrange(1,5)
            if ms and rng.randrange(5)==0:
                ms.append(rng.choice(ms))
            else:
                ms.append(tuple((rng.randrange(2),rng.randrange(n),rng.randrange(n)) for _ in range(n)))
        ans=synthesize(ms)
        rows=set()
        search(ms,lambda mask: rows.add(tuple(i for i,b in enumerate(mask) if b)),stats())
        assert formula(rows)[0]==ans["price"]
        blocks=ans["blocks"]
        actual=set()
        for row in rows:
            ids=[i for i,b in enumerate(blocks) if b[0] in row]
            assert tuple(x for i in ids for x in blocks[i])==row
            actual.update(zip(ids,ids[1:]))
        assert sorted(actual)==ans["edges"]
        if ans["certificate"]:
            _,i,j,p,q,word=ans["certificate"]
            states=[0]*len(ms)
            for letter in word:
                states=[machine[u][letter+1] for machine,u in zip(ms,states)]
            ids=[r for r,b in enumerate(blocks) if ms[b[0]][states[b[0]]][0]]
            assert (i,j) in zip(ids,ids[1:])
            for row in rows:
                ids=[r for r,b in enumerate(blocks) if b[0] in row]
                if (i,j) not in zip(ids,ids[1:]):
                    assert (p or i not in ids) and (q or j not in ids)
        k=str(ans["price"])
        counts[k]=counts.get(k,0)+1
    return counts

if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(implicit=independent_test(),small=validate()),indent=2))
