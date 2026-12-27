"""Two choices of future rules, one scoring model. Run without dependencies."""
from itertools import combinations, product
import json

from ranks import Menu


# Columns 0..3 are one extra red/blue vote in the first/second contest.
# A row is a possible answer. None retires it forever. At an empty ballot
# any tied maximum is valid. Stopping before a selection is also allowed.
LATEST = [
    [1,0,None,None], # first contest, red
    [0,1,None,None], # first contest, blue
    [0,0,1,0],       # second contest, red
    [0,0,0,1],       # second contest, blue
]

# Columns 4 and 5 select the first or second contest. Votes may arrive
# before or after selection. Two incompatible selections leave no answer.
LATE_CHOICE = [
    [2,2,2,2,None,None], # pending until the selection, wins on nonempty votes
    [1,0,0,0,0,None],
    [0,1,0,0,0,None],
    [0,0,1,0,None,0],
    [0,0,0,1,None,0],
]


def audit():
    latest,late = Menu(LATEST),Menu(LATE_CHOICE)
    a,b = latest.compile("choice"),late.compile("choice")
    assert (latest.degree("choice"),late.degree("choice"))==(1,2)
    # With two simultaneous polls, the derived state stores two margins.
    before = (0,0,0,1,2,3,3)
    c,t = b.consume(before)
    assert t==(2,-1) and b.read((c,t))==0
    assert b.read(b.step((c,t),4))==1
    assert b.read(b.step((c,t),5))==4
    assert a.consume(before)[1]==(-1,)
    # Verify every pair, including ones that only differ in the sign of
    # the eventual answer after a common suffix. No tie is used.
    m = 8
    history = {p:(0,1,2,3)+(0,)*(2*p[0])+(2,)*(2*p[1])
               for p in product(range(m),repeat=2)}
    states = {p:b.consume(w) for p,w in history.items()}
    tests = 0
    for p,q in combinations(history,2):
        i = 0 if p[0]!=q[0] else 1
        blue = 2*min(p[i],q[i])+1
        z = (1+2*i,)*blue+(4+i,)
        assert states[p]!=states[q]
        for h in (p,q):
            # Compare against direct vote subtraction, not the compiler.
            w = history[h]+z
            margin = w.count(2*i)-w.count(2*i+1)
            assert margin != 0
            assert b.read(b.consume(w))==1+2*i+int(margin<0)
        assert b.read(b.consume(history[p]+z))!=b.read(b.consume(history[q]+z))
        tests += 1
    return dict(latest_only=latest.degree("choice"),select_later=late.degree("choice"),
                votes=["A red","A blue","B red","B blue"],
                derived_margin_rows=[list(v[:4]) for v in late.space(15,"choice")],
                example_margins=list(t),selected=["A red","B blue"],
                prefix_count=len(history),distinct_states=len(set(states.values())),
                common_suffix_separations=tests)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(audit(),indent=2))
