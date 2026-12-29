"""Cross-check counts with tabulated graph counts and unordered component sizes.

Run with Python 3.10+ in the same folder as results.txt. The latter is stdout
of the supplied audit.js. No external packages, network or JavaScript needed.
"""
from collections import Counter
from math import comb, factorial as fac, prod
from pathlib import Path
import json, re

# OEIS A001187, A095983, A059166 and A006129 respectively.
# Index 0 of component arrays is unused. A singleton is connected, has no
# bridge and has no leaf in our conventions. A leaf has degree exactly one.
C = [0, 1, 1, 4, 38, 728, 26704, 1866256]
B = [0, 1, 0, 1, 10, 253, 11968, 1047613]
U = [0, 1, 0, 1, 10, 253, 12058, 1052443]
Q = [1, 0, 1, 4, 41, 768]

def partitions(r, least=1):
    if r == 0:
        yield ()
    for i in range(least, r+1):
        for tail in partitions(r-i, i):
            yield (i+1,) + tail

def ways(N, sizes, counts):
    h = sum(sizes)
    if h > N:
        return 0
    a = fac(N) * prod(counts[j] for j in sizes)
    d = (fac(N-h) * prod(fac(j) for j in sizes)
         * prod(fac(t) for t in Counter(sizes).values()))
    assert a % d == 0
    return a // d

def by_sizes(n, s):
    k, m = s//2, s//2 - 1
    assert s in [6,8,10,12] and n >= s
    N = max(n+k-2, 4*k-2 if n%2 else 0)
    t = 1+comb(N,2) if n%2 and n<=3*k else 0
    if t and n<3*k:
        return {2*k:t}
    out = Counter()
    for r in range(k+1):
        for a in partitions(r):
            total = ways(N,a,C)
            if r<k:
                out[k+2 if sum(a)<=m else k+1] += total
                continue
            feasible = total - ways(N,a,B)
            # Count shapes attaining A or B as a union. In (3,3) use
            # the complement: both connected triples are triangles.
            if len(a)==1:
                special = total-ways(N,a,U)
            elif a==(2,k) or a==tuple(sorted((m,2,2))):
                special = total
            elif a==tuple(sorted((m,3))):
                special = feasible if m==3 else total*3//4
            else:
                special = 0
            assert 0 <= special <= feasible
            out[k+1] += special
            out[k] += feasible-special
    assert out[k+2]==sum(comb(N,i)*Q[i] for i in range(m+1))
    if t:
        out[k+2]-=t
        out[2*k]+=t
    return {d:x for d,x in sorted(out.items()) if x}

def main():
    raw=Path(__file__).with_name("results.txt").read_bytes()
    data=raw.decode('utf-16' if raw.startswith(b'\xff\xfe') else 'utf-8-sig')
    seen = 0
    weights = orbits = checks = 0
    for line in data.splitlines():
        if line.startswith('n='):
            n,s,N = map(int,re.findall(r'\d+',line))
        elif line.startswith('D shapes '):
            match=re.fullmatch(r'D shapes (.+) labelled (.+)   total (\d+)',line)
            orbits += sum(json.loads(match[1]).values())
            got = {int(d):x for d,x in json.loads(match[2]).items()}
            assert got == by_sizes(n,s) and sum(got.values())==int(match[3])
            weights += sum(got.values())
            seen += 1
            print('colouring search', n,s,got)
        elif line.endswith(' OK'):
            n,s=map(int,line.split()[0].split(','))
            it=iter(map(int,line.split()[1].split(',')))
            got={d:x for d,x in zip(it,it) if x}
            assert got == by_sizes(n,s)
            checks += 1
            print('component check', n,s,got)
    assert (seen,orbits,weights,checks)==(8,127,1972539,12)
    print('Passed. 8 colour searches, 127 parameter-specific orbits,',
          '1972539 labelled edge sets and 12 component checks.')
    print('Connected on six specified vertices. Without leaves but with a bridge:',
          U[6]-B[6], 'or',comb(13,6)*(U[6]-B[6]),'on a 13-vertex host.')

if __name__=='__main__':
    main()
