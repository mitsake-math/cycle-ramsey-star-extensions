"""Read-only audit of all 50 ordinary representatives; mathematical proofs are in the Lean sources."""
from pathlib import Path
import json,math
p=Path(__file__).resolve().parent
rows=json.loads((p/'ordinary-charts.json').read_text())
for n,N,count,total in [(8,9,24,113472),(9,10,26,247446)]:
 group=[r for r in rows if r['n']==n];assert len(group)==count and sum(r['weight'] for r in group)==total
 for j,r in enumerate(group):
  raw=r['rows'];short=r['upper_rows'];assert len(raw)==N and len(set(r['order']))==N
  ar=lambda i,j:(raw[i]>>j)&1
  assert all(not ar(i,i) for i in range(N))
  assert all(ar(i,j)==ar(j,i)==((short[min(i,j)] if min(i,j)<len(short) else 0)>>max(i,j)&1) for i in range(N) for j in range(N))
  deg=[b.bit_count() for b in raw];near=[sum(2**deg[y] for y in range(N) if ar(x,y)) for x in range(N)]
  fixed=[];bound=1
  for x in r['order']:
   bound*=sum(y not in fixed and deg[y]==deg[x] and near[y]==near[x] and all(ar(x,z)==ar(y,z) for z in fixed) for y in range(N));fixed.append(x)
  assert bound==r['stabilizer_bound'] and bound*r['weight']==math.factorial(N)
  f=(p/('A5Ordinary%dPage%02d.lean'%(n,j//4))).read_text()
  assert ('def ordinary%dR%02d:Entry:=(['%(n,j)+','.join(map(str,short))+'],0,%d)'%r['weight']) in f
print('OK: 24/26 ordinary red-graph representatives, 113472/247446 labelled colourings and all 50 input transcriptions.')

