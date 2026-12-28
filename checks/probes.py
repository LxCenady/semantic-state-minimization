"""Finite probe families with tight delay. All operations are exact."""
from fractions import Fraction as Q
from observable import affine,row,scalar,Tests


def corridor(p):
    """Walk out and back. A productive loop is available only at the far end."""
    assert p>=1
    reads = [[((1,0,0),(0,1,0))]]+[[] for _ in range(p-1)]
    I = scalar(2,1,[0,0])
    edges = [(i,i+1,I) for i in range(p-1)]+[(i+1,i,I) for i in range(p-1)]
    edges.append((p-1,p-1,scalar(2,Q(1,2),[0,1])))
    return Tests(2,reads,edges),(1,2),(2,4)


def rotation(m,n,gates=None):
    """Two cyclic banks, strictly positive weights and fresh neutral writes."""
    d = m+n
    if gates is None:
        gates = [1-Q(1,2*m*n)]
    a = [Q(1,m)+int(i==0) for i in range(m)]
    b = [Q(1,n)+int(i==0) for i in range(n)]
    denom = row([0]*m+b+[2])
    num = row(a+[v/2 for v in b]+[1])
    edges = []
    for g in gates:
        assert 0<g<1
        nexts = [(i+1)%m for i in range(m)]+[m+(i+1)%n for i in range(n)]
        A = [[g*int(j==t) for j in range(d)] for t in nexts]
        edges.append((0,0,affine(A,[0]*m+[1-g]*n)))
    z = [(int(i==m-1)-Q(1,2*m))/4 for i in range(m)]
    x = row(z+[1]*n)
    y = row(z+[1+int(i==n-1)-Q(1,2*n) for i in range(n)])
    return Tests(d,[[(num,denom)]],edges),x,y


def compressed():
    reads = [[((1,1,0,0,0),(1,1,1,0,1))]]
    edges = []
    for k in range(3):
        # x_3 never contracts and never influences an answer.
        A = [[Q(1,2)*int(j==i) for j in range(4)] for i in [1,0,2,3]]
        A[-1][-1] = 1
        edges.append((0,0,affine(A,[Q(int(i==k),2) for i in range(4)])))
    return Tests(4,reads,edges)
