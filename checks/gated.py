"""Optimal finite codes for addressed overwrites with reciprocal-integer decay.

Keys are 0..d-1. The input writes at most r distinct keys with values in [0,1].
The persistent state is one integer smaller than size. All else is scratch.
"""
from bisect import bisect_left
from fractions import Fraction as Q
from math import comb,ceil


def choose_index(a):
    """Colexicographic rank of a sorted subset of 0..n-1."""
    return sum(comb(x,i+1) for i,x in enumerate(a))


def unchoose(n,h,k):
    assert 0<=k<comb(n,h)
    out = []
    for i in range(h,0,-1):
        lo,hi = i-1,n
        while hi-lo>1:
            mid = (lo+hi)//2
            if comb(mid,i)<=k:
                lo = mid
            else:
                hi = mid
        out.append(lo)
        k -= comb(lo,i)
        n = lo
    assert not k
    return out[::-1]


def select(k,taken):
    """The kth available key in increasing order, starting at zero."""
    for x in taken:
        if x>k:
            break
        k += 1
    return k


class AddressCode:
    def __init__(self,d,b,eps,r=1,beta=1):
        assert isinstance(b,int) and b>=2 and d>=1 and 1<=r<=d and eps>0
        self.d,self.b,self.r = d,b,r
        self.eps = Q(eps)
        self.beta = Q(beta)
        assert 0<self.beta<=1
        self.gamma = (1-self.beta)/self.b
        self.step = 2*self.eps*(1-self.gamma)
        self.levels = ceil(1/(2*self.eps))
        # A band [lo,hi] becomes legal at one particular age.
        self.bands = []
        top = self.levels-1
        while top:
            self.bands.append((top//b+1,top))
            top //= b
        self.depth = len(self.bands)
        self.count = [{} for _ in range(self.depth+1)]
        for k in range(min(d,r*self.depth)+1):
            self.count[-1][k] = 1
        for j in range(self.depth-1,-1,-1):
            for k in range(min(d,r*j)+1):
                self.count[j][k] = sum(s for h,s in self.options(j,k))
        self.size = self.count[0][0]
        self.bits = (self.size-1).bit_length()

    def options(self,j,k):
        lo,hi = self.bands[j]
        for h in range(min(self.d,self.r*(j+1))-k+1):
            yield h,comb(self.d-k,h)*(hi-lo+1)**h*self.count[j+1][k+h]

    def quantize(self,x,old=0):
        x = Q(x)
        assert 0<=x<=1 and 0<=old<self.levels
        start = self.beta*x+self.gamma*old*self.step
        return max(0,ceil(start/self.step)-1)

    def read(self,index,key):
        assert 0<=key<self.d
        digit = self.unpack(index).get(key,0)
        return min(Q(1),digit*self.step+self.eps)

    def update(self,index,writes):
        assert len(writes)<=self.r
        old = self.unpack(index)
        digits = {i:z//self.b for i,z in old.items() if z>=self.b}
        for i,x in writes.items():
            assert 0<=i<self.d
            v = self.quantize(x,old.get(i,0))
            if v:
                digits[i] = v
            else:
                digits.pop(i,None)
        return self.pack(digits)

    def pack(self,digits):
        """Map a valid sparse vector to its contiguous integer rank."""
        assert all(0<=i<self.d and 0<z<self.levels for i,z in digits.items())
        used = []
        index = 0
        for j,(lo,hi) in enumerate(self.bands):
            keys = sorted(i for i,z in digits.items() if lo<=z<=hi)
            k,h = len(used),len(keys)
            assert k+h<=min(self.d,self.r*(j+1))
            index += sum(v for a,v in self.options(j,k) if a<h)
            pos = choose_index([i-bisect_left(used,i) for i in keys])
            for i in keys:
                pos = pos*(hi-lo+1)+digits[i]-lo
            index += pos*self.count[j+1][k+h]
            used = sorted(used+keys)
        assert len(digits)==len(used) and 0<=index<self.size
        return index

    def unpack(self,index):
        """Recover a valid sparse vector. Index zero always decodes to zeros."""
        assert 0<=index<self.size
        used,out = [],{}
        for j,(lo,hi) in enumerate(self.bands):
            k = len(used)
            for h,v in self.options(j,k):
                if index<v:
                    break
                index -= v
            pos,index = divmod(index,self.count[j+1][k+h])
            vals = []
            for i in range(h):
                pos,z = divmod(pos,hi-lo+1)
                vals.append(lo+z)
            keys = [select(i,used) for i in unchoose(self.d-k,h,pos)]
            out.update(zip(keys,reversed(vals),strict=True))
            used = sorted(used+keys)
        assert index==0
        return out

    def realizing_inputs(self,index):
        """A packing witness in the exact regime. Each key is written only once."""
        m = self.levels-1
        assert self.beta>m*2*self.eps
        order = sorted(self.unpack(index).items(),key=lambda e:(-e[1],e[0]))
        if not order:
            return []
        rows = [{} for i in range((len(order)+self.r-1)//self.r)]
        for i,(key,v) in enumerate(order):
            age = i//self.r
            a = Q(v*self.b**age,m)
            assert 0<=a<=1
            rows[age][key] = a
        return rows[::-1]
