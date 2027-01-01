import A5DisjointEdge
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem pairExtract{Y:List V}(e:Y.length=2):∃a b,Y=[a,b]:=by
  cases Y with
  | nil=>simp at e
  | cons a l=>cases l with
    | nil=>simp at e
    | cons b t=>
      simp only [List.length_cons] at e
      have q:t.length=0:=by omega
      exact ⟨a,b,by rw [List.length_eq_zero_iff.mp q]⟩
omit [DecidableEq V] in
theorem edgeBlockSwap{G:Graph V}(sg:Simple G){S:List V}{a b:V}(h:EdgeOnBlock G S a b):EdgeOnBlock G S b a:=by
  refine ⟨sg.2 _ _ h.1,h.2.1,?_⟩;intro x y e;rcases h.2.2 _ _ e with p|p;exact .inl (p.elim Or.inr Or.inl);exact .inr p
omit [DecidableEq V] in
theorem edgeBlockMove{G:Graph V}{S T:List V}{a b:V}(eq:∀x,x∈S ↔ x∈T)(h:EdgeOnBlock G S a b):EdgeOnBlock G T a b:=by
  refine ⟨h.1,fun f g x y xm ym=>h.2.1 f g x y ((eq x).mpr xm) ((eq y).mpr ym),?_⟩
  intro x y e;rcases h.2.2 _ _ e with p|p;exact .inl p;exact .inr ⟨(eq x).mp p.1,(eq y).mp p.2⟩
theorem restTwoFacts{X Y:List V}(nd:X.Nodup)(m:Y∈subs X 2):
    (rest X Y).Nodup ∧ (rest X Y).length=X.length-2:=by
  refine ⟨nd.filter _,?_⟩
  have c:=cutLength X (fun x=>decide (x∈Y));rw [subsCanonical nd m,(subsSound m).2] at c
  have other:X.filter (fun x=> !decide (x∈Y))=rest X Y:=by simp [rest]
  rw [other] at c;omega
def BlockCell(G:Graph V)(X Y:List V):Prop:=∃a b,Y=[a,b] ∧ Simple G ∧ EdgeOnBlock G (rest X Y) a b
theorem makeBlockCell{X Y:List V}(nd:X.Nodup)(k:Nat)(len:X.length=k+2)(hk:3≤k)(m:Y∈subs X 2):
    ∃ F:List (Graph V),F.Nodup ∧ F.length=ordinaryC k ∧ ∀G,G∈F ↔ BlockCell G X Y:=by
  obtain ⟨a,b,rfl⟩:=pairExtract (subsSound m).2
  obtain ⟨nr,le⟩:=restTwoFacts nd m
  have ne:a≠b:=by have n:=[a,b];have nn:= (subsSound m).1.nodup nd;simpa using nn
  have ao:a∉rest X [a,b]:=fun e=>(restIff.mp e).2 (by simp)
  have bo:b∉rest X [a,b]:=fun e=>(restIff.mp e).2 (by simp)
  obtain ⟨F,nf,sz,cl⟩:=familyBlock nr (by omega) ao bo ne
  refine ⟨F,nf,sz.trans (congrArg ordinaryC (by omega)),?_⟩
  intro G;constructor
  · intro t;exact ⟨a,b,rfl,(cl _).mp t⟩
  · rintro ⟨c,d,e,s,p⟩;cases e;exact (cl _).mpr ⟨s,p⟩
theorem blockCellUnique{G:Graph V}{X Y Z:List V}(nd:X.Nodup)(lg:5≤X.length)(y:Y∈subs X 2)(z:Z∈subs X 2)
    (f:BlockCell G X Y)(g:BlockCell G X Z):Y=Z:=by
  obtain ⟨a,b,rfl,sg,h⟩:=f;obtain ⟨c,d,rfl,_,p⟩:=g
  obtain ⟨nr,n⟩:=restTwoFacts nd y
  have lf:=separateLeaves sg (fun e=>(restIff.mp e).2 (by simp)) (fun e=>(restIff.mp e).2 (by simp)) p
  have ord:=seperateUnique sg nr (by omega) h ⟨_,p.1,lf.1⟩ ⟨_,sg.2 _ _ p.1,lf.2⟩ p.1
  rw [←subsCanonical nd y,←subsCanonical nd z];apply List.filter_congr;intro v _
  rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;rfl;simp [or_comm]
theorem pairSubset{X:List V}(nd:X.Nodup){a b:V}(am:a∈X)(bm:b∈X)(ne:a≠b):
    ∃Y,Y∈subs X 2 ∧ (Y=[a,b] ∨ Y=[b,a]):=by
  classical
  let Y:=X.filter (fun x=>decide (x=a ∨ x=b))
  have eq(x:V):x∈Y ↔ x∈[a,b]:=by
    simp only [Y,List.mem_filter,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨And.right,fun z=>⟨z.elim (fun q=>q ▸ am) (fun q=>q ▸ bm),z⟩⟩
  have ndY:Y.Nodup:=nd.filter _
  have size:Y.length=2:=Nat.le_antisymm (size_le ndY (fun x m=>(eq x).mp m)) (size_le (show [a,b].Nodup by simp [ne]) (fun x m=>(eq x).mpr m))
  have key:Y∈subs X 2:=by rw [←size];exact subsFilter X _
  refine ⟨Y,key,?_⟩;obtain ⟨c,d,e⟩:=pairExtract size;rw [e];simp only [e,List.mem_cons,List.not_mem_nil,or_false] at eq
  have ca: c=a ∨ c=b:=(eq c).mp (.inl rfl);have da:d=a ∨ d=b:=(eq d).mp (.inr rfl)
  have cd:c≠d:=by simpa [e] using ndY
  rcases ca with rfl|rfl <;> rcases da with rfl|rfl <;> simp_all
#print axioms makeBlockCell
#print axioms blockCellUnique
end A5.Components
