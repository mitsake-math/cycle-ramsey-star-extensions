"""Post-search checks for the A5 review. Python 3.10+, standard library.
Run after run.ps1 or use the included logs. No conjecture prunes the .cs search.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb as C, factorial as fac
from pathlib import Path
import re
root=Path(__file__).resolve().parent
def parts(E):
    adj={}
    for a,b in E:
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    seen=set()
    for v in adj:
        if v in seen:continue
        S={v}; todo=[v]
        while todo:
            for t in adj[todo.pop()]:
                if t not in S:S.add(t);todo.append(t)
        seen.update(S)
        yield S
def rank(E):
    return sum(len(S)-1 for S in parts(E))
def h(E):return len(set().union(*E))
def D(n,s,E):
    if n==s<=4:return 4 if not E else -1
    if s%2:return n if len(E)<=1 else -1
    if s==4:
        if n==5:return 4 if len(E)<=1 else -1
        sizes=sorted(map(len,parts(E)))
        if sizes==[2]*len(E):return 4 if 2*len(E)<=n-3 else 3
        return 3 if sizes==[2]*(len(E)-2)+[3] and len(E)>=2 else -1
    k=s//2;m=k-1
    if n%2 and n<=3*k and len(E)<2:return 2*k
    if n%2 and n<3*k:return -1
    if h(E)<=m:return m+3
    if rank(E)<=m:return m+2
    B=[E-{e} for e in E if rank(E-{e})==m]
    if not B:return -1
    if min(map(h,B))==m+1:return m+2
    if any(len(S)==m and sum(a not in S for a,b in E)==2 for S in parts(E)):return m+2
    return m+1

@lru_cache(None)
def connected(j):
    # Exhaust all simple labelled graphs on the support of ONE component.
    # No graph with a nontrivial component larger than k+1 has rank <= k.
    H=Counter()
    pairs=list(combinations(range(j),2))
    for code in range(1<<len(pairs)):
        E={e for i,e in enumerate(pairs) if (code>>i)&1}
        if len(E)<j-1 or rank(E)!=j-1:continue
        leaf=min(Counter(x for e in E for x in e).values())==1
        hasbridge=leaf or any(rank(E-{e})<j-1 for e in E)
        H[j,leaf,hasbridge,len(E)]+=1
    return H

def expected(n,s,N):
    if n==s<=4:return Counter({4:1})
    if s%2 or (n,s)==(5,4):return Counter({n if s%2 else 4:1+C(N,2)})
    if s==4:
        cnt=Counter()
        for t in range(n//2+1):
            cnt[4 if 2*t<=n-3 else 3]+=fac(n)//(fac(n-2*t)*2**t*fac(t))
            if 2*t+3<=n:cnt[3]+=3*C(n,3)*fac(n-3)//(fac(n-3-2*t)*2**t*fac(t))
        return cnt
    k=s//2;m=k-1
    if n%2 and n<3*k:return Counter({2*k:1+C(N,2)})
    types=[(key,w) for j in range(2,k+2) for key,w in sorted(connected(j).items())]
    out=Counter()
    def walk(L,idx,r,t,num,den):
        if t>N or r>k:return
        if r<k or any(z[2] for z in L):
            J=[z[0] for z in L]; E=sum(z[3] for z in L)
            if n%2 and n==3*k and E<2:a=2*k
            elif t<=m:a=m+3
            elif r<k:a=m+2
            elif (len(J)==1 and L[0][1]) or (len(J)==2 and 2 in J):a=m+2
            elif any(z[0]==m and E-z[3]==2 for z in L):a=m+2
            else:a=m+1
            f,rem=divmod(num*fac(N),den*fac(N-t))
            assert not rem
            out[a]+=f
        if r==k:return
        for i in range(idx,len(types)):
            z,w=types[i];j=z[0]
            if r+j-1>k:break
            walk(L+[z],i,r+j-1,t+j,num*w,den*fac(j)*(1+L.count(z)))
    walk([],0,0,0,1,1)
    return out
def Z(n,s,N,w):
    a=1+w;b=2+w
    def T(t):return C(2*t-2,t-1)*(1+a*(t-1)**2)//2
    if n==s<=4:return 12 if n==3 else 72
    if s%2:return T(n)*(2 if n==s else 1)
    if (n,s)==(5,4):return T(4)
    if s==4:
        M=[1,1]
        for i in range(2,n):M.append(M[-1]+(i-1)*a*M[-2])
        q=n-1
        return n*((1+q*w)*M[q]+q*(1+(q-1)*a)*M[q-1])
    if n==s==6:return sum(c*w**j for j,c in enumerate((34104,93912,86100,28770,2100)))
    k=s//2;q=n-1;m=k-1
    if n%2 and n<3*k:return T(s)
    A=[b**C(t,2) for t in range(m+1)]; H=[0]; G=[1]
    for t in range(1,m+1):
        H.append(A[t]-sum(C(t-1,i-1)*H[i]*A[t-i] for i in range(1,t)))
        G.append(sum(C(t-1,i-1)*H[i]*(1+q*(b**i-1))*G[t-i] for i in range(1,t+1)))
    z=(1+(n==s))*C(N,m)*((1+a*C(q,2))*G[m]+q*A[m]*a*a*(q-1)*C(q-1,2))
    return z+(T(s) if n%2 and n==3*k else 0)
def match(E):
    if not E:return 0
    e=next(iter(E))
    return max(match(E-{e}),1+match({f for f in E if set(e).isdisjoint(f)}))
def run(file):
    txt=file.read_text()
    n,s,N=map(int,re.findall(r'\d+',txt.splitlines()[0]))
    coeff=[int(c) for c in re.findall(r'j=\d+ labelled=(\d+)',txt)]
    total,orbits,nf,shapes=map(int,re.search(r'total=(\d+) orbits=(\d+) distinctF=(\d+) shapes=(\d+)',txt).groups())
    assert sum(coeff)==total and 'partitions=' in txt
    # Both polynomials have degree <= C(N,2); evaluations determine all coefficients.
    for w in range(C(N,2)+1):
        assert sum(c*w**j for j,c in enumerate(coeff))==Z(n,s,N,w),(n,s,w)
    dist=Counter();count=0;edges=[]
    for line in txt.splitlines():
        if not line.startswith('F '):continue
        _,d,weight,*es=line.split()
        E={tuple(map(int,e.split('-'))) for e in es}
        assert D(n,s,E)==int(d),(n,s,E,d)
        dist[int(d)]+=int(weight)
        count+=1;edges.append((len(E),match(E)))
    assert sum(dist.values())==nf and count==shapes
    assert dist==expected(n,s,N),(n,s,dist,expected(n,s,N))
    if s%2==0 and s>=6 and (n%2==0 or n>=3*s//2):
        k=s//2;m=k-1
        for p in range(1,k+1):
            j=max(1,2*p-2-m)
            assert max(e for e,u in edges if u>=p)==C(m-j+2,2)+j
    return n,s,N,coeff[0],total,orbits,nf,shapes,dict(sorted(dist.items()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    lines=sorted(run(f) for f in root.glob('run-*-*.txt'))
    assert len(lines)==22
    print('n s N ordinary covers orbits F types D:labelled')
    for row in lines:print(*row)
    print('OK',len(lines),'instances,',sum(x[-2] for x in lines),'F types with multiplicity across instances,',sum(x[5] for x in lines),'cover orbits')

