"""Independent tabulation of optimal bounded and unbounded states on small machines."""
from functools import lru_cache
from itertools import product
import json
import islpy as isl

from affine import Transducer, unit, D, CTX
from horizons import Program,Q
from horizon_check import endpoint


def threshold(t):
    # Convert a predicate into a total Boolean output graph.
    return lambda p,x,y: f"(({t(p,x)}) and {y}=1) or ((not ({t(p,x)})) and {y}=0)"


def examples():
    I,J = unit(1),unit(2)
    Z = ((0,),)
    swap = ((0,1),(1,0))
    copy = ((1,0),(1,0))
    margin = {0:[(0,I,(1,)),(0,I,(-1,))]}
    yield "leader",margin,threshold(lambda p,x:x[0]+">=0"),lambda p,x:int(x[0]>=0),1
    yield "same_count",margin,threshold(lambda p,x:x[0]+"=0"),lambda p,x:int(x[0]==0),1
    yield "residue",margin,lambda p,x,y:y+"=("+x[0]+") mod 3",lambda p,x:x[0]%3,0
    yield "swap", {0:[(0,J,(1,0)),(0,swap,(0,0))]},\
        lambda p,x,y:y+"="+x[0],lambda p,x:x[0],2
    yield "copy", {0:[(0,J,(1,0)),(0,copy,(0,0)),(0,swap,(0,0))]},\
        lambda p,x,y:y+"="+x[0],lambda p,x:x[0],2
    yield "reset", {0:[(0,I,(1,)),(0,Z,(0,))]},\
        threshold(lambda p,x:x[0]+">=3"),lambda p,x:int(x[0]>=3),0
    # Distinct control states, the same output on every continuation.
    yield "aliases", {0:[(1,I,(2,)),(0,Z,(0,))],1:[(0,I,(2,)),(1,Z,(0,))]},\
        lambda p,x,y:y+"="+x[0],lambda p,x:x[0],1
    # State determines the effect of the next input. Reachable via a and b.
    yield "ordered", {0:[(0,I,(1,)),(1,I,(0,))],1:[(1,I,(-1,)),(0,I,(0,))]},\
        threshold(lambda p,x:x[0]+">=0"),lambda p,x:int(x[0]>=0),1
    yield "reflection", {0:[(0,I,(1,)),(0,((-1,),),(0,))]},\
        threshold(lambda p,x:x[0]+">0"),lambda p,x:int(x[0]>0),1
    # A one-way change of phase, after which the previous count is irrelevant.
    yield "retire", {0:[(0,I,(1,)),(1,Z,(1,))],1:[(1,I,(0,)),(1,I,(1,))]},\
        lambda p,x,y:y+"="+x[0],lambda p,x:x[0],1
    yield "flat", {0:[(0,J,(1,0)),(0,J,(0,1))]},\
        lambda p,x,y:y+"=1",lambda p,x:1,0


def brute(m,read,H):
    """Enumerate the entire prefix tree and compare common future subtrees."""
    @lru_cache(None)
    def tree(s,k):
        p,x = s
        z = read(p,x)
        if k==0:
            return z,()
        return z,tuple(tree(m.step(s,i),k-1) for i in range(len(m.table[p])))
    @lru_cache(None)
    def prune(t,k):
        return t[0],tuple(prune(x,k-1) for x in t[1]) if k else ()
    root = (0,(0,)*m.d)
    layer = [root]
    # Bucket by length. Deeper residuals can be served by earlier states.
    count = total = 0
    cuts = []
    for h in range(H+1):
        k = H-h
        here = {tree(s,k) for s in layer}
        total += len(layer)
        if h==0:
            prior = set()
        else:
            prior = {prune(t,k) for t in prior}
        count += len(here-prior)
        cuts.append(count)
        prior |= here
        if h<H:
            layer = [m.step(s,i) for s in layer for i in range(len(m.table[0]))]
    return cuts,total


def language(table,outputs,H):
    level = [0]
    stream = []
    seen,profile = set(),[]
    for d in range(H+1):
        stream.extend(outputs[p] for p in level)
        seen.update(level)
        profile.append(len(seen))
        if d<H:
            level = [table[p][i] for p in level for i in range(2)]
    return tuple(stream),tuple(profile)


def dfa_minima(H):
    """Enumerate all binary-input Boolean machines with <=3 states."""
    best = {}
    for n in range(1,4):
        for m in product(range(n),repeat=n*2):
            table = [m[2*i:2*i+2] for i in range(n)]
            for out in product((0,1),repeat=n):
                word,seq = language(table,out,H)
                old = best.get(word,seq)
                best[word] = tuple(min(x,y) for x,y in zip(old,seq))
    return best


def direct(m,read,H):
    level = [(0,(0,)*m.d)]
    vals = []
    for h in range(H+1):
        vals.extend(read(p,x) for p,x in level)
        if h<H:
            level = [m.step(s,i) for s in level for i in range(2)]
    return tuple(vals)


def synthesized():
    """Run generated programs back through the general compiler."""
    out = []
    for s in [(Q(5,3),),(Q(2),Q(3)),(Q(1),Q(2)),(Q(1),Q(1))]:
        prog = Program({s:1})
        m = Transducer(prog.table,prog.relation)
        assert m.degree==len(s)
        for bounded in (True,False):
            assert m.certify(bounded)
        m.births()
        count = 0
        if min(s)>1:
            lower = 2*len(s)+(len(s)+1)*max(v.numerator for v in s)
            for h in range(lower,lower+18):
                for bounded in (True,False):
                    assert m.count(h,bounded)==endpoint(s,h,bounded)
                    count += 1
            # Match the full named-state sets at every H from the threshold.
            if len(s)==1:
                rule = """[H] -> {
                  [a,0,2a] : a>=0 and 2+5*floor((a+2)/3)<=H;
                  [a,2,x] : exists (t: t>=0 and x=3t and
                    a=1+5*floor((t+1)/2)-t and a+t+1<=H);
                  [2,2,-3]; [2,3,0] }"""
            else:
                rule = """[H] -> {
                  [a,0,a,0] : a>=0 and 4+2a<=H;
                  [a,2,u,x] : exists (t: t>=0 and u>=0 and x=2t and
                    a=1+u+t and 4+2u+3t<=H);
                  [a,3,u,t] : u>=0 and t>=0 and a=2+u+3*floor((t+1)/2)-t
                    and 4+2u+3*floor((t+1)/2)<=H;
                  [a,4,t,0] : t>=0 and a=3+t and 4+2t<=H;
                  [3,3,0,-1]; [4,5,0,0] }"""
            active = isl.Set("[H] -> { : H>="+str(lower)+" }")
            got = m.names[1].intersect_params(active)
            want = isl.Set(rule).intersect_params(active)
            assert got.is_equal(want), (str(got.subtract(want))[:300],str(want.subtract(got))[:300])
        out.append(dict(slopes=list(map(str,s)),degree=m.degree,
                        simulations=2,endpoint_comparisons=count))
    return out


def audit():
    checks = []
    total = automatic = listed = cuts = 0
    candidate = [dfa_minima(h) for h in range(5)]
    for name,table,relation,out,r in examples():
        m = Transducer(table,relation)
        assert m.degree==r, (name,m.degree,r)
        profile = m.profile()
        for bounded in (True,False):
            assert m.certify(bounded)
            automatic += 1
        seq,uniform = [],[]
        for h in range(9):
            expected,count = brute(m,out,h)
            total += count
            result = m.count(h)
            curve = [m.count(h,prefix=t) for t in range(h+1)]
            assert curve==expected, (name,h,curve,expected)
            cuts += len(curve)
            seq.append(result)
            uniform.append(m.count(h,False))
            assert result==expected[-1]<=uniform[-1],(name,h,expected,result)
            if h<len(candidate) and len(table[0])==2:
                word = direct(m,out,h)
                if set(word)<={0,1}:
                    ref = candidate[h].get(word)
                    if ref is None:
                        assert result>3
                    else:
                        assert tuple(curve)==ref
                    listed += 1
        if name=="swap":
            # Identity of parametric sets, not extrapolation from a few values.
            rule = "[H] -> { [a,p,x0,x1] : p=0 and H>=0 and x0>=0 and x1>=0 and " \
                   "((x1=0 and x0=a and a<=H) or (x1>0 and a=x0+x1+1 and a<H)) }"
            assert m.names[1].is_equal(isl.Set(rule))
            assert seq==[1]+[h+1+(h-1)*(h-2)//2 for h in range(1,9)]
        if name=="leader":
            assert seq==list(range(1,10)) and uniform==list(range(1,18,2))
            rule = "{ [a] -> [H] : (a=0 and H=0) or (a>0 and 2a-1<=H<=2a) }"
            assert profile.is_equal(isl.Map(rule))
        checks.append(dict(name=name,degree=r,bounded=seq,uniform=uniform))
    return dict(islpy=isl.__version__,machines=len(checks),symbolic_simulations=automatic,
                prefix_occurrences=total,cutoff_counts=cuts,
                finite_dfa_comparisons=listed,counts=checks,synthesized=synthesized())


if __name__=="__main__":
    assert __debug__
    print(json.dumps(audit(),indent=2))
