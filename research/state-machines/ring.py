"""Search cyclic words for a gap between one reply and continued service.

One action, fixed canonical states, local current readout, one incoming bit
per tick, arbitrary initial position. Width is ceil(log2(number of states)).
"""
from itertools import product
import json
from fdsm import World, Storage, bits, paid_table, minimize


def cycle(word):
    n = len(word)
    return World(tuple(str(i+1) for i in range(n)),tuple(word),
                 {"tick":tuple((i+1)%n for i in range(n))})


def once(m):
    # A letter with d distinct successors requires ceil(d/2) labels.
    # Pair the possible successor symbols. A one-bit reply selects a member.
    nxt = m.move["tick"]
    options = {a:sorted({m.see[nxt[x]] for x,s in enumerate(m.see) if s==a})
               for a in set(m.see)}
    return Storage.make(m, [(a,options[a].index(m.see[nxt[x]])//2)
                            for x,a in enumerate(m.see)])


def ternary(n):
    # Label names canonicalized by first use. Rotation is not factored out.
    for tail in product("ABC",repeat=n-1):
        if "C" not in tail or "B" not in tail or tail.index("C")<tail.index("B"):
            continue
        yield 'A'+''.join(tail)


def check_four(word):
    """Independent test for a four-state implementation on three symbols.
    Each symbol needs a different state. A three-way branch must split.
    With four states, only one symbol can split and only into two groups.
    """
    n=len(word)
    letters=sorted(set(word))
    assert len(letters)==3
    branches=[a for a in letters
              if len({word[(i+1)%n] for i,c in enumerate(word) if c==a})>2]
    if not branches:
        return True
    if len(branches)>1:
        return False
    split=branches[0]
    positions=[i for i,a in enumerate(word) if a==split]
    for mask in range(1,1<<(len(positions)-1)):
        v=list(word)
        for j,i in enumerate(positions[1:]):
            if (mask>>j)&1:
                v[i]='*'
        edges={x:set() for x in v}
        for x,y in zip(v,v[1:]+v[:1]):
            edges[x].add(y)
        if max(map(len,edges.values()))<=2:
            return True
    return False


def experiment():
    stats={}
    first=None
    for n in range(3,10):
        checked=gap=0
        for word in ternary(n):
            w=cycle(word)
            z=once(w)
            future=paid_table(w,['tick'],1)
            assert future['lower_states']==len(z)
            assert (future['states']<=4)==check_four(word)
            if z.width<future["bits"]:
                if first is None:
                    first=word
                gap+=1
            checked+=1
        stats[n]=dict(checked=checked,strict_width_gaps=gap)
    assert first=="AABABACBB"
    m=cycle(first)
    z=once(m)
    forever=paid_table(m,['tick'],1)
    assert z.encode==(0,0,1,0,1,2,3,1,1)
    assert forever["source"]["install"]==(0,0,1,0,1,2,3,4,1)
    return dict(by_length=stats,first=first,once=dict(states=len(z),bits=z.width,install=z.encode),
                forever=forever,disconnected=len(minimize(m,['tick'])[0]),
                scope="Three output labels. One public rotation. Local current answer. "
                      "Any start. Canonical storage. Gap in fixed widths. No rotation quotient.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(experiment(),indent=2))
