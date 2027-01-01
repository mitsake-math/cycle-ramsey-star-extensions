"""Recompute Table 1 and compare with the archived orbit-search output.
Run python3 check.py (Python >=3.9, standard library). Also check Z at
more points than its degree for the eight searched parameter pairs.
The (6,6) polynomial is a regression test of the reported coefficients.
"""
from functools import lru_cache
from math import comb as C
from pathlib import Path
import re, json

def spectrum(n,s):
    k=s//2
    m=k-1
    N=max(n+k-2,4*k-2 if n%2 else 0)
    def total(j): return 2**C(j,2)
    @lru_cache(None)
    def conn(j):
        return total(j)-sum(C(j-1,i-1)*conn(i)*total(j-i) for i in range(1,j))
    @lru_cache(None)
    def noiso(j):
        return total(j)-sum(C(j,i)*noiso(i) for i in range(j))
    @lru_cache(None)
    def branch(a,t):
        if not t: return 1
        return sum(C(t-1,i-1)*a*i*conn(i)*branch(a,t-i) for i in range(1,t+1))
    @lru_cache(None)
    def block(j):
        return conn(j)-sum(C(j-1,i-1)*block(i)*branch(i,j-i) for i in range(1,j))
    @lru_cache(None)
    def G(t,r,w):
        if not t: return int(r==0)
        return sum(C(t-1,i-1)*w(i)*G(t-i,r-i+1,w) for i in range(1,min(t,r+1)+1))
    low=sum(G(N,i,conn) for i in range(k))
    bridged=G(N,k,conn)-G(N,k,block)
    top=sum(C(N,i)*noiso(i) for i in range(m+1))
    leaf=sum((-1)**(i+1)*C(k+1,i)*(k+1-i)**i*conn(k+1-i) for i in range(1,k+1))
    A=C(N,k+1)*leaf+C(N,k+2)*C(k+2,2)*conn(k)
    p=0 if m==2 else 3*C(m+3,3)*conn(m)-(90 if m==3 else 0)
    d=15 if m==2 else 3*C(m+4,4)*conn(m)
    S=A+C(N,m+3)*p+C(N,m+4)*d
    hist={k:bridged-S,k+1:low-top+S,k+2:top}
    if n%2 and n<=3*k:
        z=1+C(N,2)
        if n<3*k: hist={}
        else: hist[k+2]-=z
        hist[2*k]=z
    return N,{a:b for a,b in hist.items() if b}

def covers(n,s,w):
    if (n,s)==(6,6): return 34104+93912*w+86100*w**2+28770*w**3+2100*w**4
    k=s//2
    m,q=k-1,n-1
    a,b=1+w,2+w
    T=C(4*k-2,2*k-1)*(1+a*(2*k-1)**2)//2
    if n%2 and n<3*k: return T
    M=[b**C(i,2) for i in range(m+1)]
    red=[0]
    rooted=[1]
    for j in range(1,m+1):
        red.append(M[j]-sum(C(j-1,i-1)*red[i]*M[j-i] for i in range(1,j)))
        rooted.append(sum(C(j-1,i-1)*red[i]*(1+q*(b**i-1))*rooted[j-i] for i in range(1,j+1)))
    S=(1+(n==s))*C(q+m,m)*((1+a*C(q,2))*rooted[m]+q*M[m]*a*a*(q-1)*C(q-1,2))
    return S+(T if n%2 and n==3*k else 0)

def check():
    rows=[(6,6),(7,6),(8,6),(9,6),(10,6),(11,6),(8,8),(10,8),(9,8),(11,8),(12,8),(10,10)]
    data=Path(__file__).with_name("audit.log").read_text(encoding="utf8")
    labels=shapes=0
    for i,(n,s) in enumerate(rows):
        N,h=spectrum(n,s)
        r,first,last=re.search(rf'^Table {n} {s} ([0-9,]+) (\d+) (\d+)$',data,re.M).groups()
        it=iter(map(int,r.split(',')))
        assert {d:v for d,v in zip(it,it) if v}==h
        assert (covers(n,s,0),covers(n,s,1))==(int(first),int(last))
        if i<8:
            chunk=data.split(f'n={n} s={s} N={N}\n')[1].split(f'PASS {n} {s}\n')[0]
            assert 'mismatched shapes 0' in chunk
            a,b=re.search(r'D shapes (\{.*?\}) labelled (\{.*?\})',chunk).groups()
            assert {int(d):v for d,v in json.loads(b).items()}==h
            shapes+=sum(json.loads(a).values())
            labels+=sum(h.values())
            coeff=list(map(int,re.search(r'coefficients ([0-9 ]+)   total',chunk)[1].split()))
            assert len(coeff)<=C(N,2)+1
            for w in range(C(N,2)+1):
                assert sum(v*w**j for j,v in enumerate(coeff))==covers(n,s,w)
        print(n,s,N,*[h.get(d,0) for d in range(4,9)])
    assert (shapes,labels)==(127,1972539)
    print("OK:",shapes,"classes,",labels,"labelled prescriptions in eight searches.")
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O so that assertions are enabled")
    check()
