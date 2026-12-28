"""Arithmetic circuits -> binary rank-two feasibility, with optional witnesses.

A gate specifies a relation on scalar labels. A field-valued assignment
is never needed to compile the circuit. Supplying a rational solution
allows a second pass producing concrete factors for regression tests.
"""
from fractions import Fraction as Q

from positive import check
from ranks import dot


INF = -1


def cycle_pairs(rr,cc):
    return tuple((rr[i],cc[j]) for i in range(3) for j in (i,(i-1)%3))


def cycle_factors(rows,cols):
    """Solve for six nonzero multipliers in alternating order."""
    rs,cs = [Q(1),None,None],[None]*3
    for i in range(3):
        cs[i] = 1/(rs[i]*dot(rows[i],cols[i]))
        nxt = (i+1)%3
        t = 1/(cs[i]*dot(rows[nxt],cols[i]))
        if nxt:
            rs[nxt] = t
        else:
            assert rs[nxt]==t
    return tuple([tuple(k*z for z in v) for k,v in zip(m,part,strict=True)]
                 for m,part in ((rs,rows),(cs,cols)))


class Circuit:
    """Two reference coordinates fix the scale. Scalar labels start at 0 and 1."""
    def __init__(self,witness=False):
        self.witness = witness
        self.entries = {(0,0):1,(1,1):1,(1,0):0,(0,1):0}
        self.rows = {0:(1,0),1:(0,1)}
        self.cols = dict(self.rows)
        self.row = {INF:0,0:1}
        self.col = {INF:1,0:0}
        self.val = {0:Q(0)}
        self.next = 2
        self.cycles = 0
        one = self.wire(1)
        assert one==1
        self.entries[self.row[one],0] = 1

    def wire(self,value=None):
        t = len(self.val)
        n = self.next
        self.next += 1
        self.row[t] = self.col[t] = n
        self.entries[n,1] = self.entries[0,n] = 1
        self.entries[n,n] = 0
        self.val[t] = v = Q(value) if self.witness else Q(0)
        if self.witness:
            self.rows[n] = (v,1)
            self.cols[n] = (1,-v)
        return t

    def cycle(self,r,c):
        """Make fresh occurrences even when two scalar labels coincide."""
        new = tuple(range(self.next,self.next+3))
        self.next += 3
        self.cycles += 1
        for i,u,v in zip(new,r,c,strict=True):
            self.entries[i,self.col[u]] = self.entries[self.row[v],i] = 0
        for e in cycle_pairs(new,new):
            self.entries[e] = 1
        if self.witness:
            R,C = cycle_factors([self.rows[self.row[i]] for i in r],
                                [self.cols[self.col[j]] for j in c])
            self.rows.update(zip(new,R,strict=True))
            self.cols.update(zip(new,C,strict=True))

    def _add(self,x,y,z):
        if self.witness:
            assert self.val[x]==self.val[y]+self.val[z] and self.val[y]
        self.cycle((x,INF,y),(z,0,INF))

    def add(self,x,y,z):
        """Impose x=y+z even when the variables coincide or vanish."""
        v = self.val
        shift = next(Q(i) for i in (1,2) if v[y]!=-i)
        h = self.wire(shift)
        a = self.wire(v[x]+shift)
        b = self.wire(v[y]+shift)
        self._add(a,h,x)
        self._add(b,h,y)
        self._add(a,b,z)

    def _nonzero_complement(self,u):
        z = self.wire(1-self.val[u])
        self._add(1,u,z)
        return z

    def _mul(self,y,z):
        """Nonzero product with a first argument different from one."""
        v = self.val
        if self.witness:
            assert v[y] not in (0,1) and v[z]!=0
        x = self.wire(v[y]*v[z])
        a,b,c = [self._nonzero_complement(u) for u in (x,y,z)]
        self.cycle((a,INF,b),(c,0,1))
        return x

    def mul(self,x,y,z):
        """Impose x=y*z with unrestricted values using four shifted products."""
        v = self.val
        a = next(Q(i) for i in (2,3,4) if v[y]+i not in (0,1))
        b = next(Q(i) for i in (1,2) if v[z]+i)
        u,w = self.wire(a),self.wire(b)
        p,q = self.wire(v[y]+a),self.wire(v[z]+b)
        self._add(p,u,y)
        self._add(q,w,z)
        t,f,g,h = [self._mul(i,j) for i,j in ((p,q),(p,w),(u,q),(u,w))]
        # x+f+g=t+h
        j,k = self.wire(v[f]+v[g]),self.wire(v[t]+v[h])
        self._add(j,f,g)
        self._add(k,t,h)
        self.add(k,x,j)

    def solution(self):
        assert self.witness and check(self.entries,(self.rows,self.cols))
        return self.rows,self.cols

    def read(self,solution):
        """Decode every scalar without presuming the reference basis."""
        R,C = solution
        check(self.entries,solution)
        values = {i:dot(R[self.row[i]],C[0]) for i in self.val}
        assert values[0]==0 and values[1]==1
        return values
