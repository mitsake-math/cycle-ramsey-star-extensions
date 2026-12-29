from itertools import combinations
from math import comb
from collections import Counter
def profile(n):
    pairs=list(combinations(range(n),2))
    ans=Counter()
    for mask in range(1<<len(pairs)):
        g=[0]*n
        for j,(a,b) in enumerate(pairs):
            if mask>>j&1:
                g[a]|=1<<b
                g[b]|=1<<a
        def reachable():
            seen=1
            while True:
                new=seen
                for i in range(n):
                    if (seen>>i)&1:new|=g[i]
                if new==seen:return seen
                seen=new
        if reachable()!=2**n-1:continue
        if min(x.bit_count() for x in g)==1:
            ans['leaf']+=1
            continue
        for a,b in pairs:
            if not g[a]>>b&1:continue
            g[a]^=1<<b;g[b]^=1<<a
            t=reachable()
            g[a]^=1<<b;g[b]^=1<<a
            if t!=2**n-1:
                assert n==6 and t.bit_count()==3 and mask.bit_count()==7
                ans['bridge_no_leaf']+=1
                break
        else:ans['bridgeless']+=1
    print(n,ans, sum(ans.values()), {k:v*comb(13,6) for k,v in ans.items()} if n==6 else '')
for n in range(3,7): profile(n)
