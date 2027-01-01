import A5HFSMiddleDegree
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def partialSum (d:Nat→Nat)(n:Nat):=sumOn (List.range n) d
private theorem partialSumSucc (d:Nat→Nat)(n:Nat):partialSum d (n+1)=partialSum d n+d n:=by
  have aux (l:List Nat)(z:Nat):(l++[z]).sum=l.sum+z:=by
    induction l with|nil=>simp|cons a l ih=>change a+(l++[z]).sum=a+l.sum+z;rw [ih];omega
  simp [partialSum,sumOn,List.range_succ,aux]
private theorem middleAdd (d:Nat→Nat)(D:Nat):∀q:Nat,(∀i,i<q → d (3+2*i)+d (3+2*i+1)≤D) →
    partialSum d (3+2*q)≤d 0+d 1+d 2+q*D:=by
  intro q;induction q with
  | zero=>intro _;simp [partialSum,sumOn,List.range_succ,Nat.add_assoc]
  | succ q ih=>
    intro p;have old:=ih (fun i lt=>p i (by omega))
    have last:=p q (by omega)
    rw [show 3+2*(q+1)=(3+2*q+1)+1 by omega,partialSumSucc,partialSumSucc,Nat.succ_mul q D];omega

theorem middleOdd {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(odd:n%2=1)
    (f:RimFrame G U n)(mx:IsMaximum f)(middle:exteriorSum f=n-2)(ord:degOn G f.b U≤degOn G f.a U)
    (dense:(n-1)*(n-1)+4<4*edgeCount G U):Nonempty (Cycle G (n-1)):=by
  classical
  apply Classical.byContradiction;intro ban
  let c:=f.c;let L:=n-2;let q:=(n-7)/2
  have nf:n=2*q+7:=by dsimp [q];omega
  obtain ⟨t,mt,word⟩:=middleWord sg big odd f ban middle ord
  let v:=iterateStep c.next t;let d(i:Nat):=degOn G (v i) U
  obtain ⟨ret,nd,all⟩:=cycleTrace c mt
  have m(i:Nat):v i∈c.s:=traceInside c mt i
  have atA(i:Nat)(lt:i<L)(lo:2≤i)(par:i%2=0):G f.a (v i):=(word i lt).1.mpr ⟨lo,par⟩
  have atB(i:Nat)(lt:i<L)(lo:3≤i)(par:i%2=1):G f.b (v i):=(word i lt).2.mpr ⟨lo,par⟩
  have st:stitch c f.a f.b (v 4):=Or.inl ⟨atA 4 (by dsimp [L];omega) (by decide) (by decide),atB 5 (by dsimp [L];omega) (by decide) (by decide)⟩
  obtain ⟨h,perm,tr⟩:=trackStitch sg big f (m 4) st
  have keep(i:Nat)(lt:i<L)(ne:i≠4):v i∈h.s ∧ h.next (v i)=v (i+1):=
    tr _ (m i) (fun eq=>ne (injectionRange nd lt (by omega) eq))
  have ex:=keep (L-1) (by dsimp [L];omega) (by dsimp [L];omega)
  have e0:=keep 0 (by dsimp [L];omega) (by decide);have e1:=keep 1 (by dsimp [L];omega) (by decide)
  have step:h.next (v (L-1))=v 0:=by rw [ex.2,show L-1+1=L by dsimp [L];omega];exact ret
  have four:=fourCap sg f mx (by omega) h perm (by omega) ban ex.1
  unfold rimSum at four;rw [step,e0.2,e1.2] at four
  have curd(i:Nat):degOn G (v i) h.s=d i:=degPerm G _ perm
  rw [curd,curd,curd,curd] at four
  have regular(i:Nat)(lim:i<q):d (3+2*i)+d (3+2*i+1)≤exteriorSum f:=by
    let k:=2+2*i
    have aa:=atA k (by dsimp [k,L];omega) (by dsimp [k];omega) (by dsimp [k];omega)
    have bb:=atB (k+3) (by dsimp [L,k];omega) (by dsimp [k];omega) (by dsimp [k];omega)
    have jump:iterateStep c.next (v k) 3=v (k+3):=iterateAdd ..
    have res:=rotatePair sg f big mx _ (m k) (.inl ⟨aa,jump.symm ▸ bb⟩)
    change d (k+1)+d (k+1+1)≤_ at res;rw [show k+1=3+2*i by dsimp [k];omega] at res;exact res
  have dp:=middleDegree sg big odd f ban mt word
  change 2*d (L-2)≤n-1 at dp
  have sum:=middleAdd d _ q regular
  have tail:partialSum d L≤d 0+d 1+d 2+q*exteriorSum f+d (L-2)+d (L-1):=by
    have e:3+2*q=L-2:=by dsimp [L];omega
    rw [e] at sum
    have e1:partialSum d (L-1)=partialSum d (L-2)+d (L-2):=by simpa [show L-2+1=L-1 by dsimp [L];omega] using partialSumSucc d (L-2)
    have e2:partialSum d L=partialSum d (L-1)+d (L-1):=by simpa [show L-1+1=L by dsimp [L];omega] using partialSumSucc d (L-1)
    omega
  have pc:c.s.Perm ((List.range L).map v):=permSameLength c.nd (fun x m=>(all x).mp m) (by simp [c.len,L])
  have sums:=sumPerm pc (fun x=>degOn G x U)
  have whole:=sumPerm f.part (fun x=>degOn G x U)
  change degOn G f.a U+ (degOn G f.b U+sumOn c.s (fun x=>degOn G x U))=sumOn U (fun x=>degOn G x U) at whole
  rw [handshake G sg] at whole
  have cs:sumOn c.s (fun x=>degOn G x U)=partialSum d L:=by simpa [partialSum,sumOn,d,List.map_map,Function.comp_def] using sums
  rw [cs] at whole
  change degOn G f.a U+degOn G f.b U=n-2 at middle
  change d (L-1)+d 0+(d 1+d 2)≤2*n-2 at four
  have df:exteriorSum f=2*q+5:=by change degOn G f.a U+degOn G f.b U=2*q+5;omega
  rw [df,Nat.mul_add] at tail
  rw [nf,show 2*q+7-1=2*q+6 by omega] at dense
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at dense
  omega
#print axioms middleOdd
end A5.HFS
