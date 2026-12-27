"""Literal controls for the first decision. Python 3, standard library only."""
from itertools import combinations
from math import isqrt

def partitions(n, m=None):
    if n == 0:
        yield ()
        return
    for i in range(min(n, n if m is None else m), 0, -1):
        for tail in partitions(n-i, i):
            yield (i,)+tail

def pairs(q):
    for n in range(q+1):
        for a in partitions(n):
            for b in partitions(q-n):
                yield a,b

def corners(x):
    return sum(len(set(a)) for a in x)

def vertices(q):
    return {x for x in pairs(q) if corners(x) == isqrt(4*q+1)-1}

def cells(a):
    return {(i,j) for i,r in enumerate(a,1) for j in range(1,r+1)}

def dist(x,y):
    assert len(x)==len(y)
    return sum(len(cells(a)^cells(b)) for a,b in zip(x,y))

def staircase(s):
    return tuple(range(s,0,-1))

def diag(s,p,q):
    assert sum(p)+sum(q)<=s
    base=sorted(staircase(s)+q,reverse=True)
    return tuple(r+sum(x>=i for x in p) for i,r in enumerate(base,1))

def test():
    for family,h,ks,want in [('S',0,[1,2,3],[1,0,0]), ('P',1,[1,2,3,4],[10,6,6,6])]:
        for k,expected in zip(ks,want):
            q=k*k+(k if family=='P' else 0)+h
            v=vertices(q)
            e=[(x,y) for x,y in combinations(sorted(v),2) if dist(x,y)==2]
            dif=[(x,y) for x,y in e if len(set(x[0]))!=len(set(y[0]))]
            assert len(e)==expected
            assert len(v)==(2 if family=='S' else 6)
            assert len(dif)==((1 if family=='S' else 4) if k==1 else 0)
            print(family,'h,k,q',h,k,q,'vertices,edges,cross',len(v),len(e),len(dif))
            if family=='P':
                A=(diag(k,(1,),()),staircase(k))
                B=(diag(k,(),(1,)),staircase(k))
                C=(staircase(k+1),staircase(k-1))
                assert {A,B,C}<=v and dist(A,B)==2 and dist(A,C)==2*k
                print('A,B,C',A,B,C,'distAB,AC',dist(A,B),dist(A,C))
    x,y=((2,),()),((),(2,))
    X,Y=diag(2,*x),diag(2,*y)
    assert corners(x)==corners(y)==1<isqrt(9)-1
    assert (X,Y)==((3,2),(2,2,1)) and dist(x,y)==4 and dist((X,),(Y,))==2
    assert (cells(X)&cells(Y))-cells(staircase(2))=={(2,2)}
    print('section4',X,Y,'outer,inner',dist((X,),(Y,)),dist(x,y),'shared (2,2)')
    # Same first-component weight and correct profiles, wrong containment.
    h,k=2,3
    U,V=(4,1),staircase(3)
    W,Z=staircase(3),(3,2)
    v=vertices(k*k+h)
    assert {(U,V),(W,Z)}<=v and (sum(W)-sum(U),sum(Z)-sum(V))==(1,-1)
    assert dist((U,V),(W,Z))==4 and cells(U)-cells(W)=={(1,4)}
    U1=(3,1,1)
    assert (U1,V) in v and dist((U1,V),(W,Z))==2
    print('same weights false, true:',(U,V),(W,Z),4,(U1,V),(W,Z),2)
    print('PASS')
if __name__=='__main__': test()
