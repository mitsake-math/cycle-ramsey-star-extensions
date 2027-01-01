import A5BridgeBranchJoin
namespace A5.BridgeTree
open Components TCount
def Counted {A:Type}(P:A→Prop)(n:Nat):Prop:=∃L:List A,L.Nodup ∧ L.length=n ∧ ∀x,x∈L ↔ P x
theorem countedUnique {A:Type}{P:A→Prop}{m n:Nat}(p:Counted P m)(q:Counted P n):m=n:=by
  classical
  obtain ⟨L,nl,rfl,e⟩:=p;obtain ⟨R,nr,rfl,f⟩:=q
  exact Nat.le_antisymm (size_le nl (fun x h=>(f x).mpr ((e x).mp h))) (size_le nr (fun x h=>(e x).mpr ((f x).mp h)))
theorem countedList {A:Type}{L:List A}(nd:L.Nodup):Counted (fun x=>x∈L) L.length:=⟨L,nd,rfl,fun _=>Iff.rfl⟩
theorem countedProd{A B:Type}{P:A→Prop}{Q:B→Prop}{a b:Nat}(p:Counted P a)(q:Counted Q b):
    Counted (fun z:A×B=>P z.1 ∧ Q z.2) (a*b):=by
  obtain ⟨L,nl,rfl,e⟩:=p;obtain ⟨R,nr,rfl,f⟩:=q
  refine ⟨cart L R,cartND nl nr,by simp only [cart,flatLen,List.length_map,cartConst],?_⟩
  exact fun z=>cartMem.trans (and_congr (e _) (f _))
theorem countedMap{A B:Type}{P:A→Prop}{Q:B→Prop}{n:Nat}(p:Counted P n)(f:A→B)
    (sound:∀x,P x→Q (f x))(inj:∀x y,P x→P y→f x=f y→x=y)(surj:∀y,Q y→∃x,P x ∧ f x=y):Counted Q n:=by
  obtain ⟨L,nl,rfl,h⟩:=p;refine ⟨L.map f,?_,by simp,?_⟩
  · apply List.pairwise_map.mpr;apply nl.imp_of_mem;intro x y hx hy ne eq;exact ne (inj x y ((h x).mp hx) ((h y).mp hy) eq)
  · intro y;constructor
    · intro z;obtain ⟨x,xm,rfl⟩:=List.mem_map.mp z;exact sound x ((h x).mp xm)
    · intro z;obtain ⟨x,q,eq⟩:=surj y z;exact List.mem_map.mpr ⟨x,(h x).mpr q,eq⟩
theorem countedPartition{A B:Type}(I:List B)(nd:I.Nodup)(P:A→Prop)(f:A→B)(w:B→Nat)
    (good:∀x,P x→f x∈I)(cells:∀i,i∈I→Counted (fun x=>P x ∧ f x=i) (w i)):
    Counted P (I.map w).sum:=by
  classical
  let cell(i:{b // b∈I}):List A:=Classical.choose (cells i i.property)
  have h(i:{b // b∈I}): (cell i).Nodup ∧ (cell i).length=w i ∧ ∀x,x∈cell i ↔ P x ∧ f x=i.val:=
    Classical.choose_spec (cells i i.property)
  let L:=I.attach.flatMap cell
  refine ⟨L,?_,?_,?_⟩
  · apply List.pairwise_flatMap.mpr;refine ⟨fun i _=>(h i).1,?_⟩
    have a:List.Pairwise (fun x y:{b // b∈I}=>x.val≠y.val) I.attach:=List.pairwise_map.mp (by simpa using nd:(I.attach.map Subtype.val).Nodup)
    apply a.imp;intro i j ne x mx y my eq;subst y;exact ne ((((h i).2.2 x).mp mx).2.symm.trans (((h j).2.2 x).mp my).2)
  · change (I.attach.flatMap cell).length=_;rw [flatLen]
    have eq:(I.attach.map (fun i=>(cell i).length))=I.attach.map (fun i=>w i.val):=List.map_inj_left.mpr (fun i _=>(h i).2.1)
    rw [eq];simp
  · intro x;constructor
    · intro m;obtain ⟨i,_,xm⟩:=List.mem_flatMap.mp m;exact (((h i).2.2 x).mp xm).1
    · intro xp;let i:{b // b∈I}:=⟨f x,good x xp⟩
      exact List.mem_flatMap.mpr ⟨i,List.mem_attach ..,((h i).2.2 x).mpr ⟨xp,rfl⟩⟩
theorem bins {V:Type}[DecidableEq V]{r:V}{l:List V}(nd:(r::l).Nodup)(f:Nat→Nat→Nat):
    ((keysOf r l).map (fun X=>f X.length (rest (r::l) X).length)).sum=
    ((List.range (l.length+1)).map (fun i=>binom l.length i*f (i+1) (l.length-i))).sum:=by
  have plus(x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a t ih=>simp [ih,Nat.add_assoc]
  have flat {A B:Type}(L:List A)(g:A→List B)(v:B→Nat):
      ((L.flatMap g).map v).sum=(L.map (fun x=>((g x).map v).sum)).sum:=by
    induction L with|nil=>rfl|cons a t ih=>simp [plus,ih]
  have cst {A:Type}(l:List A)(c:Nat):(l.map (fun _=>c)).sum=l.length*c:=by
    induction l with|nil=>simp|cons a t ih=>simp [ih,Nat.add_mul,Nat.add_comm]
  unfold keysOf;rw [flat];apply congrArg List.sum;apply List.map_inj_left.mpr
  intro i _;let L:=anchored r l i
  have eq:L.map (fun X=>f X.length (rest (r::l) X).length)=L.map (fun _=>f (i+1) (l.length-i)):=by
    apply List.map_inj_left.mpr;intro X hx;rw [(anchoredSize hx).1,complementSize nd hx]
  rw [eq,cst];simp [L,anchored,subsCount]
#print axioms countedPartition
#print axioms bins
end A5.BridgeTree
