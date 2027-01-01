from pathlib import Path
from itertools import combinations,permutations
import time,sys
B=Path(__file__).resolve().parent;w=B
def make(n,wild,missing,tag):
 E=list(combinations(range(n),2));idx={t:i for i,t in enumerate(E)}
 def edge(a,b):return idx[tuple(sorted((a,b)))]
 def mask(lst):return sum(1<<i for i in lst)
 miss=mask(edge(*x) for x in missing);wld=mask(edge(*x) for x in wild)
 full=(1<<len(E))-1-miss
 cs=[[],[]]; used=set()
 for C,L in enumerate([5,4]):
  for u in combinations(range(n),L):
   for v in permutations(u[1:]):
    if v[0]>v[-1]:continue
    vs=(u[0],)+v;es=mask(edge(x,y) for x,y in zip(vs,vs[1:]+vs[:1]))
    if es&miss:continue
    cs[C].append((es,vs))
 def ix(m):
  while m:
   t=m&-m;yield t.bit_length()-1;m^=t
 def ed(i):return ' '.join(map(str,E[i]))
 def var(i,c):return 'rb'[c]+str(i)
 def cycle(C,vs,es):
  used.add((C,vs,es));return 'f'+str(C)+'x'+str(es)+' h '+' '.join(var(i,C) for i in ix(es))
 def cover(i):return 'h.co '+ed(i)+' (by decide)'+(' (by decide)' if miss else '')
 nodes=[]
 def walk(r,b):
  stack=len(nodes);nodes.append(None)
  entry=(r,b);z=[]
  while True:
   dom=full&~(r|b);step=None;sc=[0]*len(E)
   for c,eset,other in [(0,r,b),(1,b,r)]:
    for es,v in cs[c]:
     rem=es&~eset
     if not rem:
      z+=['  exact '+cycle(c,v,es)];done=True;break
     if rem&~dom:continue
     if not rem&(rem-1):
      j=rem.bit_length()-1
      if step is None:step=(c,j,v,es)
     for i in ix(rem):sc[i]+=10//rem.bit_count()
    else:continue
    break
   else:
    if step:
     c,j,v,es=step;z+=['  have '+var(j,1-c)+':'+'RB'[1-c]+' '+ed(j)+':=('+cover(j)+').resolve_'+('left' if c==0 else 'right')+' (fun '+var(j,c)+' => '+cycle(c,v,es)+')']
     if c:b0=0;r|=1<<j
     else:b|=1<<j
     continue
    assert dom
    x=max(ix(dom),key=lambda i:sc[i]);vbits=1<<x
    L=walk(r|vbits,b);Q=walk(r,b|vbits)
    z+=['  rcases '+cover(x)+' with '+var(x,0)+'|'+var(x,1)]
    for j,(u,v) in [(L,(r|vbits,b)),(Q,(r,b|vbits))]:
     z+=['  · exact t'+str(j)+' h '+' '.join(var(i,c) for c,m in enumerate((u,v)) for i in ix(m))]
   break
  args=' '.join('('+var(i,c)+':'+'RB'[c]+' '+ed(i)+')' for c,m in enumerate(entry) for i in ix(m))
  nodes[stack]='theorem t'+str(stack)+' '+args+' : False:=by\n'+'\n'.join(z)
  return stack
 walk(wld,wld)
 ns='A5.App.F'+tag
 base='A5App'+tag
 h='import A5\nnamespace '+ns+'\nabbrev P:=Graph (Fin '+str(n)+')\nstructure Bad (R B:P):Prop where\n  rs:∀a b,R a b → R b a\n  bs:∀a b,B a b → B b a\n  co:∀i j,'+('i<j → ¬(i=5 ∧ j=6) → ' if miss else 'i≠j → ')+'R i j ∨ B i j\n'
 for c,L in [(0,5),(1,4)]:
  v='abcde'[:L];h+='  n'+'rb'[c]+':∀ '+' '.join(v)+',['+','.join(v)+'].Nodup → '+' → '.join('RB'[c]+' '+a+' '+b for a,b in zip(v,v[1:]+v[:1]))+' → False\n'
 (w/(base+'Defs.lean')).write_text(h+'end '+ns+'\n')
 decl=[]
 for c,v,es in sorted(used):
  args=' '.join('('+var(i,c)+':'+'RB'[c]+' '+ed(i)+')' for i in ix(es))
  seq=[]
  for a,b in zip(v,v[1:]+v[:1]):
   term=var(edge(a,b),c);seq.append(term if a<b else '(h.'+'rb'[c]+'s _ _ '+term+')')
  decl+=['theorem f'+str(c)+'x'+str(es)+' '+args+' : False:=h.n'+'rb'[c]+' '+' '.join(map(str,v))+' (by decide) '+' '.join(seq)]
 mods=[base+'Defs'];prev=mods[0]
 def write(m,decl):
  nonlocal prev
  text='import '+prev+'\nnamespace '+ns+'\nset_option linter.unusedVariables false\nset_option maxHeartbeats 3000000\nvariable {R B:P} (h:Bad R B)\ninclude h\n'+'\n'.join(decl)+'\nend '+ns+'\n'
  (w/(m+'.lean')).write_text(text);mods.append(m);prev=m
 for i in range(0,len(decl),50):write(base+'C'+str(i//50).zfill(2),decl[i:i+50])
 for i in range(0,len(nodes),12):write(base+'T'+str(i//12).zfill(2),nodes[::-1][i:i+12])
 args=' '.join('('+var(i,c)+':'+'RB'[c]+' '+ed(i)+')' for c in [0,1] for i in ix(wld))
 write(base+'Cert',['theorem impossible '+args+':False:=t0 h '+' '.join(var(i,c) for c in [0,1] for i in ix(wld)),'#print axioms impossible'])
 (w/(tag+'modules.txt')).write_text('\n'.join(mods)+'\n')
 print(tag,len(used),len(nodes),len(mods),flush=True)
make(6,[(0,1),(0,2)],[],'Wedge')
make(6,[(0,1),(2,3)],[],'TwoPairs')
make(7,[],[(5,6)],'FiveStar')

