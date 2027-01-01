import A5TCodes
import A5CycleAverages
namespace A5.TCount
variable {V:Type} [DecidableEq V]
theorem keyUnique (H:Host V) {a:V} {l u v:List V} {k:Nat} (hk:2≤k) (ord:H.all=a::l)
    {F R B:Graph V} (o:Old F R B) {e z:Option (Mark V)}
    (cu:(u,e)∈Codes H.all a l (2*k-2)) (cv:(v,z)∈Codes H.all a l (2*k-2))
    (ru:represents H.all k u e R B) (rv:represents H.all k v z R B): u=v ∧ e=z:=by
  obtain ⟨p,pu,px,ce⟩:=ru;obtain ⟨b,bu,bx,cz⟩:=rv
  obtain ⟨mu,me⟩:=(memCodes ..).mp cu;obtain ⟨mv,mz⟩:=(memCodes ..).mp cv
  have oe:OK p e:=(marksOK p e).mp (by rw [pu,px];exact me)
  have oz:OK b z:=(marksOK b z).mp (by rw [bu,bx];exact mz)
  obtain ⟨s,sp⟩:=realizeShape (by omega) p e oe ce
  obtain ⟨t,tb⟩:=realizeShape (by omega) b z oz cz
  have same:∀i,i∈u ↔ i∈v:=by
    rcases tPartitionUnique o s t hk with h|h
    · intro i;simpa [sp,tb,pu,bu] using h i
    · have am: a∈s.p.u:=by rw [sp,pu];exact (anchoredSize mu).2.1
      have bm: a∈t.p.u:=by rw [tb,bu];exact (anchoredSize mv).2.1
      exact False.elim ((t.p.mem a).mp ((h a).mp am) bm)
  have nd:=H.nd;rw [ord] at nd
  have uv:=anchoredExt nd mu mv same
  have bc:p=b:=fieldsExt (pu.trans (uv.trans bu.symm)) (px.trans ((congrArg (rest H.all) uv).trans bx.symm))
  rw [←bc] at oz cz;exact ⟨uv,sameEncoding p oe oz ce cz⟩
theorem enumeratesT (H:Host V) {a:V} {l:List V} {k:Nat} (hk:2≤k) (ord:H.all=a::l)
    (len:l.length=(2*k-2)+(2*k-2)+1) {F R B:Graph V} (o:Old F R B) (t:TShape R B k):
    ∃c:List V×Option (Mark V), c∈Codes H.all a l (2*k-2) ∧ represents H.all k c.1 c.2 R B ∧
        ∀v,v∈Codes H.all a l (2*k-2) → represents H.all k v.1 v.2 R B → v=c:=by
  obtain ⟨u,mu,p,pu,px,z,zp⟩:=oneAnchor H hk ord len o t
  obtain ⟨e,ok,ce,_uniq⟩:=encodeT o z;rw [zp] at ok ce
  have cu:(u,e)∈Codes H.all a l (2*k-2):=(memCodes ..).mpr ⟨mu,by
    have m: e∈allMarks p.u p.x:=(marksOK p _).mpr ok;simpa [pu,px] using m⟩
  have rep:represents H.all k u e R B:=⟨p,pu,px,ce⟩
  refine ⟨(u,e),cu,rep,?_⟩;rintro ⟨v,b⟩ cv rv
  obtain ⟨eu,eb⟩:=keyUnique H hk ord o cv cu rv rep;exact Prod.ext eu eb
theorem keyTemplate (H:Host V) {a:V} {l u:List V} {k n:Nat} (hk:1≤k) (odd:n%2=1)
    (ord:H.all=a::l) (len:l.length=(2*k-2)+(2*k-2)+1) {e:Option (Mark V)} (cu:(u,e)∈Codes H.all a l (2*k-2)):
    ∃R B, Safe (isWild e) R B n (2*k) ∧ Nonempty (TShape R B k) ∧ represents H.all k u e R B ∧
      ∀R' B',represents H.all k u e R' B' → R'=R ∧ B'=B:=by
  classical
  obtain ⟨mu,me⟩:=(memCodes ..).mp cu
  obtain ⟨p,pu,px⟩:=splitOfKey H hk ord len mu
  have ok:OK p e:=(marksOK p e).mp (by rw [pu,px];exact me)
  obtain ⟨t,_pt⟩:=anyMarkShape hk p e ok
  refine ⟨red p e,blue p e,allMarksSafe hk odd p e ok,⟨t⟩,⟨p,pu,px,fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩,?_⟩
  rintro R B ⟨b,bu,bx,c⟩
  have eq:b=p:=fieldsExt (bu.trans pu.symm) (bx.trans px.symm);subst b
  exact ⟨funext (fun x=>funext (fun y=>propext (c.1 x y))),funext (fun x=>funext (fun y=>propext (c.2 x y)))⟩
noncomputable def weightOn (all:List V) (w:Nat) (c:List V×Option (Mark V)):Nat:=w^(edgeCount (isWild c.2) all)
private theorem appendWeight (x y:List Nat):(x++y).sum=x.sum+y.sum:=by
  induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
theorem globalTWeight (H:Host V) {a:V} {l:List V} {k:Nat} (hk:1≤k) (ord:H.all=a::l)
    (len:l.length=(2*k-2)+(2*k-2)+1) (w:Nat):
    ((Codes H.all a l (2*k-2)).map (weightOn H.all w)).sum =
      binom (4*k-2) (2*k-1) / 2 * (1+(1+w)*((2*k-1)*(2*k-1))):=by
  classical
  let parts:=anchored a l (2*k-2)
  let vals(u:List V):=(allMarks u (rest H.all u)).map (fun e=>(u,e))
  let factor:=1+(1+w)*((2*k-1)*(2*k-1))
  have localSum (u:List V) (mu:u∈parts):((vals u).map (weightOn H.all w)).sum=factor:=by
    obtain ⟨p,pu,px⟩:=splitOfKey H hk ord len mu
    have n:(p.u++p.x).Nodup:=List.pairwise_append.mpr ⟨p.nu,p.nx,fun x mx y my e=>(p.mem y).mp my (e ▸ mx)⟩
    have perm:(p.u++p.x).Perm H.all:=permSameLength n (fun v _=>H.full v) (by
      rw [List.length_append,p.lu,p.lx,ord,List.length_cons,len];omega)
    have eq: (vals u).map (weightOn H.all w)=(allMarks p.u p.x).map (fun e=>w^(edgeCount (isWild e) (p.u++p.x))):=by
      dsimp [vals];rw [←px,←pu,List.map_map];apply List.map_inj_left.mpr
      intro e me
      have ok:OK p e:=(marksOK _ _).mp me
      have simpF:Simple (isWild e):=by
        have o:=markedOld ok
        refine ⟨fun x h=>o.1.1 _ (((o.2.2.2 x x).mp h).1),wildSymm e⟩
      change w^(edgeCount (isWild e) H.all)=_
      rw [edgesPerm _ simpF perm]
    rw [eq];exact trueFixedWeight p w
  have total (c:List (List V)) (sub:c⊆parts):((c.flatMap vals).map (weightOn H.all w)).sum=c.length*factor:=by
    induction c with
    | nil=>simp
    | cons u c ih=>
      have lu:=localSum u (sub (List.mem_cons_self ..))
      have k:=ih (fun v mv=>sub (List.mem_cons_of_mem u mv))
      simp only [List.flatMap_cons,List.map_append,appendWeight,lu,k,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have count:parts.length=binom (4*k-2) (2*k-1)/2:=by
    dsimp [parts,anchored];rw [List.length_map,subsCount,len]
    have h:=balancedBinom (2*k-2)
    rw [show (2*k-2+1)+(2*k-2+1)=4*k-2 by omega,show 2*k-2+1=2*k-1 by omega] at h
    omega
  change ((parts.flatMap vals).map (weightOn H.all w)).sum=_;rw [total parts (fun _ h=>h),count]
#print axioms globalTWeight
#print axioms enumeratesT
#print axioms keyTemplate
end A5.TCount

