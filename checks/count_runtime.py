"""Execution of compiled count queries. Only Python's standard library is needed."""
from dataclasses import dataclass
from fractions import Fraction
from math import comb

def dot(row, x):
    return sum(a*b for a,b in zip(row,x,strict=True))

def plus(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y,strict=True))

def below(x,y):
    return all(a<=b for a,b in zip(x,y,strict=True))

def bump(x,i):
    if not 0<=i<len(x):
        raise IndexError(i)
    return x[:i]+(x[i]+1,)+x[i+1:]

def support(x):
    return sum(1<<i for i,a in enumerate(x) if a)

def number(a):
    a=Fraction(a)
    if a.denominator!=1:
        raise ArithmeticError("Nonintegral register or output")
    return int(a)

def weights(n,rules):
    """Embed *the listed comparisons* of graded lex order into one linear weight."""
    base=1+max((sum(x) for x,_ in rules),default=0)
    return tuple(base**n+base**(n-1-i) for i in range(n))

@dataclass(frozen=True)
class Formula:
    """One affine form after evaluating its ordered local floor divisions."""
    divisions: tuple
    linear: tuple
    def __call__(self,x):
        args=x
        for constant,row,den in self.divisions:
            args=args+((constant+dot(row,args))//den,)
        constant,row,den=self.linear
        return Fraction(constant+dot(row,args),den)

@dataclass(frozen=True)
class Readout:
    pieces: tuple
    def __call__(self,x):
        for guards,outputs in self.pieces:
            if all(g(x)==0 if eq else g(x)>=0 for eq,g in guards):
                return tuple(number(a(x)) for a in outputs)
        raise ValueError("Outside the compiled domain")

@dataclass(frozen=True)
class Normalizer:
    n: int
    q: int
    rules: tuple
    caps: tuple
    weight: tuple
    output: Readout
    exact: bool

    def __post_init__(self):
        for x,y in self.rules:
            if not (sum(y)<=sum(x) and dot(self.weight,y)<dot(self.weight,x)):
                raise ValueError("Rule has no certified descent")

    def normalize(self,x):
        steps=0
        while True:
            for a,b in self.rules:
                if below(a,x):
                    x=plus(b,sub(x,a))
                    steps+=1
                    break
            else:
                return x,steps

    def pack(self,x):
        code=0
        registers=[]
        for a,b in zip(x,self.caps,strict=True):
            code=code*(b+1)+min(a,b)
            if a>=b:
                registers.append(a-b)
        if len(registers)>self.q:
            raise ArithmeticError("Missing collision witness")
        return code,tuple(registers)+((0,)*(self.q-len(registers)))

    def unpack(self,s):
        code,registers=s
        digits=[]
        for b in reversed(self.caps):
            code,d=divmod(code,b+1)
            digits.append(d)
        it=iter(registers)
        return tuple(x+next(it) if x==b else x
                     for x,b in zip(reversed(digits),self.caps,strict=True))

    def start(self):
        return self.pack((0,)*self.n)

    def step_cost(self,s,i):
        x,cost=self.normalize(bump(self.unpack(s),i))
        return self.pack(x),cost

    def step(self,s,i):
        return self.step_cost(s,i)[0]

    def read(self,s):
        return self.output(self.unpack(s))

    def series(self):
        """Numerator over (1-t)^(n+1), for cumulative all-length state counts."""
        if not self.exact:
            raise ValueError("Sparse rules need not give unique representatives")
        terms={(0,)*self.n:1}
        for a,_ in self.rules:
            for x,c in list(terms.items()):
                joint=tuple(map(max,a,x))
                terms[joint]=terms.get(joint,0)-c
                if not terms[joint]:
                    del terms[joint]
        out={}
        for x,c in terms.items():
            out[sum(x)]=out.get(sum(x),0)+c
        return {k:v for k,v in sorted(out.items()) if v}

    def count(self,N):
        if N<0:
            raise ValueError("Negative length")
        return sum(c*comb(N-k+self.n,self.n) for k,c in self.series().items() if k<=N)

@dataclass(frozen=True)
class RegisterMachine:
    """Finite control selects the transition. The decoder may test registers."""
    n: int
    q: int
    threshold: int
    modulus: int
    maps: dict
    changes: dict
    readers: dict
    fixed: bool

    def start(self):
        return (0,)*self.n,(0,)*self.n,(0,)*self.q

    def face(self,caps):
        return sum(1<<j for j,c in enumerate(caps) if c==self.threshold)

    def step(self,s,i):
        if not 0<=i<self.n:
            raise IndexError(i)
        caps,res,r=s
        S=self.face(caps)
        res=res[:i]+((res[i]+1)%self.modulus,)+res[i+1:]
        if caps[i]<self.threshold:
            caps=bump(caps,i)
        T=self.face(caps)
        if self.fixed:
            r=tuple(a+row[i] for a,row in zip(r,self.maps[0],strict=True))
        elif T!=S:
            r=tuple(number(dot(row,r)) for row in self.changes[S,T])
        elif S>>i & 1:
            r=tuple(a+row[i] for a,row in zip(r,self.maps[S],strict=True))
        return caps,res,r

    def read(self,s):
        caps,res,r=s
        return self.readers[self.face(caps)](caps+res+r)


def serialize(machine):
    """Data-only JSON, with a fixed set of instruction types."""
    from dataclasses import fields
    from json import dumps

    def pack(x):
        if isinstance(x,(Formula,Readout,Normalizer,RegisterMachine)):
            return [type(x).__name__]+[pack(getattr(x,f.name)) for f in fields(x)]
        if isinstance(x,Fraction):
            return ["rational",x.numerator,x.denominator]
        if isinstance(x,dict):
            return ["map"]+[[pack(k),pack(v)] for k,v in x.items()]
        if isinstance(x,tuple):
            return ["tuple"]+[pack(v) for v in x]
        if type(x) not in (bool,int):
            raise TypeError(type(x))
        return x
    return dumps(["count-query-v1",pack(machine)],separators=(",",":"))

def deserialize(text):
    from json import loads
    constructors={t.__name__:t for t in (Formula,Readout,Normalizer,RegisterMachine)}

    def unpack(obj):
        if type(obj) in (bool,int):
            return obj
        if not isinstance(obj,list) or not obj:
            raise ValueError("Invalid payload")
        tag,*values=obj
        if tag=="tuple":
            return tuple(map(unpack,values))
        if tag=="map":
            return {unpack(k):unpack(v) for k,v in values}
        if tag=="rational" and len(values)==2 and all(type(a)==int for a in values):
            return Fraction(*values)
        if tag not in constructors:
            raise ValueError("Unknown instruction")
        return constructors[tag](*map(unpack,values))

    version,data=loads(text)
    if version!="count-query-v1":
        raise ValueError("Unknown program version")
    out=unpack(data)
    if not isinstance(out,(Normalizer,RegisterMachine)):
        raise ValueError("Expected a machine")
    return out

def main():
    from argparse import ArgumentParser
    from pathlib import Path
    from json import dumps
    from sys import stdin
    parser=ArgumentParser(description="Read space-separated letter indices. Print every prefix answer.")
    parser.add_argument("machine",type=Path)
    args=parser.parse_args()
    m=deserialize(args.machine.read_text(encoding="utf-8"))
    s=m.start()
    print(dumps(m.read(s)))
    for line in stdin:
        for token in line.split():
            s=m.step(s,int(token))
            print(dumps(m.read(s)))

if __name__=="__main__":
    main()
