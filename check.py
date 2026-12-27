"""Three exact edge constructions for the stated controls, no external dependencies.

Run with python3 -IB check.py.  Source levels are built from the empty diagram
by every legal one-cell extension, without staircase or corner restrictions.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def up(a):
    for i,x in enumerate(a+(0,)):
        if i==0 or a[i-1]>x:
            yield a[:i]+(x+1,)+a[i+1:]

@lru_cache(None)
def parts(n):
    if not n:
        return ((),)
    return tuple(sorted({v for x in parts(n-1) for v in up(x)}))

def tuples(n,r):
    if r==1:
        yield from ((x,) for x in parts(n))
    elif n>=0:
        for i in range(n+1):
            for x in parts(i):
                for tail in tuples(n-i,r-1):
                    yield (x,)+tail

def cells(t):
    return frozenset((c,i,j) for c,a in enumerate(t)
                     for i,row in enumerate(a,1) for j in range(1,row+1))

def rank(t):
    return sum(len(set(a)) for a in t)

def staircase(s):
    return tuple(range(s,0,-1))

def lift(s,p,z):
    # Inverse of the gap and multiplicity coordinates, not the row-union program in first.py.
    assert sum(p)+sum(z)<=s
    result=[]
    for i in range(1,s+1):
        width=s+1-i+sum(t>=i for t in p)
        result.extend([width]*(1+z.count(s+1-i)))
    return tuple(result)

def sorted_pair(x,y):
    assert x!=y
    return (x,y) if x<y else (y,x)

def delta(s):
    return s*(s+1)//2

def oriented_labels(h,k,sq,t):
    base={}
    reverse={}
    ordinary_sum=0
    for a in range(t+1):
        b=t-a
        j=a-k
        u=h-j*(j+int(sq))
        if u<0:
            continue
        assert u<=min(a,b)
        for z in tuples(u,4):
            p=(lift(a,*z[:2]),lift(b,*z[2:]))
            assert p not in reverse
            base[j,z]=p
            reverse[p]=j,z
        if u>0:
            ordinary_sum+=sum(comb(4+rank(w),2) for w in tuples(u-1,4))
    return base,reverse,ordinary_sum

def direct(q,t):
    nodes={p:cells(p) for p in tuples(q,2) if rank(p)==t}
    actual={(x,y) for x,y in combinations(sorted(nodes),2) if len(nodes[x]^nodes[y])==2}
    return nodes,actual

def extensions(w):
    for i in (0,1):
        for new in up(w[i]):
            yield w[:i]+(new,)+w[i+1:]

def predecessors(q,t,nodes,actual):
    # Iterate over *all* P(q-1). No restriction to maximizers at weight q-1.
    by_count={t:set(),t-1:set()}
    all_count=useful=0
    for w in tuples(q-1,2):
        all_count+=1
        children=[x for x in extensions(w) if x in nodes]
        if not children:
            continue
        useful+=1
        r=rank(w)
        assert r in (t,t-1) and len(set(children))==len(children)
        for x,y in combinations(children,2):
            edge=sorted_pair(x,y)
            assert edge not in by_count[r]
            assert nodes[x]&nodes[y]==cells(w)
            assert (len(nodes[x]|nodes[y])==q+1)
            by_count[r].add(edge)
    assert by_count[t].isdisjoint(by_count[t-1])
    assert by_count[t]|by_count[t-1]==actual
    return by_count[t],by_count[t-1],all_count,useful

def critical_unions(q,t,nodes):
    # Delete pairs of corners from the only possible minimal shapes.
    extra=set()
    cross=set()
    adjacent=set()
    for a in range(t+2):
        b=t+1-a
        if abs(a-b)>1 or delta(a)+delta(b)!=q+1:
            continue
        pair=(staircase(a),staircase(b))
        def remove(i,r):
            row=list(pair[i])
            row[r]-=1
            return pair[:i]+(tuple(z for z in row if z),)+pair[i+1:]
        for (i,r),(j,s) in combinations([(c,m) for c,v in enumerate(pair)
                                         for m in range(len(v))],2):
            x,y=remove(i,r),remove(j,s)
            assert nodes[x]|nodes[y]==cells(pair)
            edge=sorted_pair(x,y)
            if i==j and abs(r-s)==1:
                adjacent.add(edge)
                continue
            assert edge not in extra
            extra.add(edge)
            if i!=j:
                cross.add(edge)
    return extra,cross,adjacent

def gaps(s,x):
    c=cells((x,))
    return {i for i in range(1,s+2) if (0,i,s+2-i) not in c}

def label_tests(q,t,nodes,actual,base,reverse,plain,bonus,cross):
    ordinary=set()
    overlapping=set()
    for x,y in combinations(sorted(nodes),2):
        edge=x,y
        j,z=reverse[x]
        jj,zz=reverse[y]
        if j!=jj:
            assert (edge in actual)==(edge in cross)
            if edge in actual:
                assert abs(j-jj)==1
            continue
        d=len(cells(z)^cells(zz))
        if d==2:
            ordinary.add(edge)
        found=False
        for i in (0,1):
            s=len(set(x[i]))
            a,b,c,e=map(lambda p:max(p,default=0),z[2*i:2*i+2]+zz[2*i:2*i+2])
            g,g1=gaps(s,x[i]),gaps(s,y[i])
            assert g==set(range(a+1,s+2-b)) and g1==set(range(c+1,s+2-e))
            if a+e>=s+2 or b+c>=s+2:
                assert not g & g1
                found=True
                if edge in actual:
                    assert len(g)==len(g1)==1 and abs(a-c)>=2
                    assert x[1-i]==y[1-i] and d==2*abs(a-c)
                    overlapping.add(edge)
        if not found:
            assert d==len(nodes[x]^nodes[y])
        assert (edge in actual)==(d==2 or edge in overlapping)
    assert plain==ordinary and overlapping==bonus-cross
    return {(j,z) for j,z in base}, {sorted_pair(reverse[x],reverse[y]) for x,y in actual}

# Stable and critical controls, all within the paper's reported range.
CONTROLS=[('S',0,(1,2,3)),('S',1,(2,3,4)),('S',2,(3,4)),
          ('P',0,(1,2)),('P',1,(1,2,3,4)),('P',2,(2,3,4)),('P',3,(3,4))]
def main():
    wrong_max=wrong_adj=0
    for family,h,ks in CONTROLS:
        sq=family=='S'
        first=h+int(sq)
        prev=None
        critical_count=None
        for k in ks:
            q=k*k+(0 if sq else k)+h
            t=isqrt(4*q+1)-1
            assert t==2*k-int(sq)
            nodes,actual=direct(q,t)
            base,reverse,ordinary_sum=oriented_labels(h,k,sq,t)
            assert set(nodes)==set(reverse) and len(base)==len(nodes)
            plain,bonus,n,used=predecessors(q,t,nodes,actual)
            assert len(plain)==ordinary_sum
            extra,cross,adjacent=critical_unions(q,t,nodes)
            assert bonus==extra and adjacent<=plain
            if adjacent:
                # A false proof that counts consecutive deletions a second time must fail.
                assert len(plain)+len(extra|adjacent)!=len(actual)
                wrong_adj+=1
            if isqrt(4*(q-1)+1)-1==t and bonus:
                assert plain!=actual
                wrong_max+=1
            labels,edges=label_tests(q,t,nodes,actual,base,reverse,plain,bonus,cross)
            if prev is not None:
                assert prev[0]==labels
                if prev[2]:
                    assert prev[1]==edges
                else:
                    assert edges<=prev[1] and len(prev[1]-edges)==critical_count
            if k==first:
                critical_count=2*h*h+h+1 if sq else 4*h*h-2*h+2
                assert len(extra)==critical_count
                assert len(cross)==((h+1)**2 if sq else 2*h*(h+1))
            else:
                assert not bonus and not cross
            prev=(labels,edges,k>first)
            digest=sha256(repr((sorted(labels),sorted(edges))).encode()).hexdigest()
            print(f'{family} h={h} k={k} q={q} V={len(nodes)} E={len(actual)} '
                  f'ordinary={len(plain)} cross={len(cross)} same_extra={len(extra-cross)} '
                  f'pred={n} with_child={used} label_graph={digest}',flush=True)
    assert wrong_adj and wrong_max
    print('mutants caught on levels: only H(q-1)',wrong_max,'include consecutive',wrong_adj)
    print('PASS')
if __name__=='__main__':
    main()
