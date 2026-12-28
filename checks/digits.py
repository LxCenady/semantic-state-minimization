"""Minimal shift registers for a scalar decay with finite projected writes."""
from fractions import Fraction as Q


class Recent:
    def __init__(self,symbols,L,base=2,alpha=None):
        self.words = tuple(sorted(set(symbols)))
        assert self.words and L>0 and isinstance(base,int) and base>=2
        self.d = len(self.words[0])
        assert self.words[0]==(0,)*self.d
        assert all(len(v)==self.d and all(isinstance(x,int) and 0<=x<base for x in v)
                   for v in self.words)
        self.ids = {w:i for i,w in enumerate(self.words)}
        self.m = len(self.words)
        self.L = L
        self.count = self.m**L
        self.base = base
        self.alpha = Q(1,base) if alpha is None else Q(alpha)
        assert 0<self.alpha<=Q(1,base)
        self.scale = (1-self.alpha)/(base-1)
        self.error = self.alpha**L/2
        self.separation = self.scale*self.alpha**(L-1)*(1+self.alpha**L)

    def step(self,n,v):
        return (n*self.m+self.ids[v])%self.count

    def last(self,n):
        dec = []
        for _ in range(self.L):
            n,i = divmod(n,self.m)
            dec.append(self.words[i])
        return dec[::-1]

    def true(self,letters):
        x = [Q(0)]*self.d
        for w in letters:
            x = [self.alpha*a+self.scale*b for a,b in zip(x,w,strict=True)]
        return x

    def read(self,n):
        return tuple(a+self.error for a in self.true(self.last(n)))


def groups(d,g):
    """One-hot writes or a null write, queries sum a fixed group."""
    assert 1<=g<=d
    return [(0,)*g]+[tuple(int(i%g==j) for j in range(g)) for i in range(d)]
