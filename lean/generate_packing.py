from itertools import combinations
from pathlib import Path
import sys,time
import argparse
parser=argparse.ArgumentParser(description="Generate ordinary kernel-checkable Lean chord-packing proofs in a new directory; no solver or Python packages required.")
parser.add_argument("orders",type=int,nargs="+")
parser.add_argument("--out",type=Path,required=True,help="new or empty output directory")
args=parser.parse_args()
if any(n<4 for n in args.orders):parser.error("Orders must be at least 4.")
W=args.out.resolve()
W.mkdir(parents=True,exist_ok=True)
if any(W.iterdir()):parser.error("Refusing to overwrite a nonempty output directory.")

def make(n):
 E=list(combinations(range(n),2)); ne=len(E); M=(1<<ne)-1; idx={x:i for i,x in enumerate(E)}
 def ix(x,y):return idx[tuple(sorted((x,y)))]
 def indices(m):
  while m:
   a=m&-m;yield a.bit_length()-1;m^=a
 def mask(ids):return sum(1<<i for i in ids)
 rim=mask(ix(i,(i+1)%n) for i in range(n))
 parity=mask(i for i,(x,y) in enumerate(E) if x%2==y%2)
 k=(n-1)**2//4+2
 paths={}
 def grow(path,used,extra):
  if len(path)==n-1:
   if path[1]>path[-1]:return
   v=1<<ix(path[-1],path[0]);ex=extra|(v&~rim)
   if ex.bit_count()<=3 and ex not in paths:paths[ex]=path
  else:
   for t in range(path[0]+1,n):
    if used>>t&1:continue
    v=1<<ix(path[-1],t);x=extra|(v&~rim)
    if x.bit_count()<=3:grow(path+[t],used|1<<t,x)
 for a in [0,1]:grow([a],1<<a,0)
 bans=[]
 for e in sorted(paths,key=lambda m:(m.bit_count(),m)):
  if any((b&e)==b for b in bans):continue
  bans.append(e)
 used=set();nodes=[];leafs=[]
 def ep(i):return '('+','.join(map(str,E[i]))+')'
 def atom(i):return 'p '+' '.join(map(str,E[i]))
 def positive(i):
  x,y=E[i]
  if y==x+1:return '(h.rim '+str(x)+' (by decide))'
  if x==0 and y==n-1:return '(h.symm _ _ (h.rim '+str(y)+' (by decide)))'
  return 'v'+str(i)
 def nm(e):return 'c'+str(e)
 def implicit(e,m=None):
  used.add(e)
  return nm(e)+' h '+' '.join((('v'+str(i)) if (m is not None and i in m) else positive(i)) for i in indices(e))
 def recurse(yes,decno,branch):
  # branch is list (edge,bool)
  no=decno; units={}
  bad=None
  for e in bans:
   if e&no:continue
   f=e&~yes
   if not f:bad=e;break
   if not f&(f-1):units[f.bit_length()-1]=e;no|=f
  num=len(nodes);nodes.append(None)
  sig=' '.join('(v'+str(i)+' : '+('' if val else '¬ ')+atom(i)+')' for i,val in branch)
  head='theorem t'+str(num)+' '+sig+' : False:=by\n'
  if bad is not None:
   nodes[num]=head+'  exact '+implicit(bad);return num
  dom=M^yes^no; ud=[]
  for q in bans:
   if q&no:continue
   f=q&dom
   ud.append((f,q))
  neg=lambda i: ('(fun v'+str(i)+' => '+implicit(units[i],{i})+')') if i in units else 'v'+str(i)
  if not parity&~no:
   z=['  obtain ⟨i,j,ij,jn,par,g⟩:=h.parity']; epairs=list(indices(parity));ps='['+','.join(ep(i) for i in epairs)+']'
   z+=['  have cover:∀i j:Fin '+str(n)+',i.val<j.val → i.val%2=j.val%2 → (i.val,j.val)∈('+ps+' : List (Nat×Nat)):=by decide','  have which:=cover ⟨i,by omega⟩ ⟨j,jn⟩ ij par','  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which','  rcases which with '+'|'.join('⟨rfl,rfl⟩' for _ in epairs)]
   z+=['  · exact '+neg(i)+' g' for i in epairs]
   nodes[num]=head+'\n'.join(z);return num
  twos=[(f,q) for f,q in ud if f.bit_count()==2];degree=[0]*ne
  for f,q in twos:
   for i in indices(f):degree[i]+=1
  twos.sort(key=lambda fq:min(degree[i] for i in indices(fq[0])))
  alive=dom;matched=[]
  for f,q in twos:
   if f&alive==f:alive^=f;matched.append((f,q))
  if (yes|dom).bit_count()-len(matched)<k:
   bins=[];good=[]
   for i in indices(no):bins.append('.absent '+ep(i));good.append(neg(i))
   for f,q in matched:
    i,j=list(indices(f));bins.append('.excl '+ep(i)+' '+ep(j));good.append('(fun v'+str(i)+' v'+str(j)+' => '+implicit(q,{i,j})+')')
   for i in indices(yes|alive):bins.append('.one '+ep(i));good.append('trivial')
   name='b'+str(num);prefix='def '+name+' : List Pack.Bin:=['+','.join(bins)+']\n'
   z=['  apply Pack.contradiction h '+name,'  · exact ⟨'+','.join(good+['trivial'])+'⟩','  · decide','  · decide']
   nodes[num]=prefix+head+'\n'.join(z);leafs.append(num);return num
  sc=[0]*ne
  for f,q in ud:
   for j in indices(f):sc[j]+=4 if f.bit_count()==2 else 1
  x=max(indices(dom),key=lambda i:(sc[i],degree[i]));bit=1<<x
  left=recurse(yes|bit,decno,branch+[(x,True)]);right=recurse(yes,decno|bit,branch+[(x,False)])
  arg=' '.join('v'+str(i) for i,_ in branch)+' v'+str(x)
  nodes[num]=head+'  by_cases v'+str(x)+':'+atom(x)+'\n  · exact t'+str(left)+' h '+arg+'\n  · exact t'+str(right)+' h '+arg
  return num
 recurse(rim,0,[])
 cs=[]
 for q in sorted(used):
  path=paths[q];args=' '.join('(v'+str(i)+':'+atom(i)+')' for i in indices(q));a=path[0];l='['+','.join(map(str,path[1:]))+']'
  sub='(by intro t m;simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with '+'|'.join('rfl' for _ in path)+' <;> decide)'
  edges=[]
  for x,y in zip(path,path[1:]+path[:1]):
   v=positive(ix(x,y))
   if x>y:v='(h.symm _ _ '+v+')'
   edges.append(v)
  cs+=['theorem '+nm(q)+' '+args+' : False:=by\n  apply h.ban '+str(a)+' '+l+' rfl (by decide) '+sub+'\n  exact ⟨'+','.join(edges)+'⟩']
 mods=[];prev='A5Packing'
 def mod(name,decl,printend=False):
  nonlocal prev
  (W/(name+'.lean')).write_text('import '+prev+'\nnamespace A5.Pen.P'+str(n)+'\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 24000\nset_option linter.unusedVariables false\nset_option linter.unusedSectionVars false\nvariable {p:Graph Nat} (h:Data '+str(n)+' p)\ninclude h\n'+'\n'.join(decl)+'\nend A5.Pen.P'+str(n)+'\n')
  prev=name;mods.append(name)
 for j in range(0,len(cs),32):mod('A5Pack'+str(n)+'C'+str(j//32).zfill(2),cs[j:j+32])
 rev=nodes[::-1]
 for j in range(0,len(rev),8):mod('A5Pack'+str(n)+'T'+str(j//8).zfill(2),rev[j:j+8])
 mod('A5Pack'+str(n)+'Cert',['theorem impossible:False:=t0 h','#print axioms impossible'])
 (W/('Pack'+str(n)+'modules.txt')).write_text('\n'.join(mods)+'\n')
 print(n,'cycles',len(cs),'nodes',len(nodes),'leafs',len(leafs),'mod',len(mods),'bytes',sum((W/(m+'.lean')).stat().st_size for m in mods),flush=True)
for a in args.orders:make(a)

