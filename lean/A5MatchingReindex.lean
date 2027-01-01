import A5MatchingTransport
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V] {F:Graph V}{k:Nat}
def swapId {A:Type} [DecidableEq A](a b x:A):A:=if x=a then b else if x=b then a else x
theorem invol {A:Type}[DecidableEq A](a b x:A):swapId a b (swapId a b x)=x:=by by_cases a=b <;> by_cases x=a <;> by_cases x=b <;> simp_all [swapId]
structure Renumber (k:Nat) where
 f:Fin k→Fin k
 inj:∀i j,f i=f j → i=j
 onto:∀j,∃i,f i=j
def transposition {k:Nat}(a b:Fin k):Renumber k:=
  ⟨swapId a b,fun i j e=>(invol a b i).symm.trans ((congrArg (swapId a b) e).trans (invol a b j)),
    fun i=>⟨swapId a b i,invol a b i⟩⟩
theorem finThree (i:Fin 3):i=0 ∨ i=1 ∨ i=2:=by have h:=i.isLt;apply Or.imp (fun t=>Fin.ext t) _ (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega);exact fun h=>h.imp Fin.ext Fin.ext
def orderThree (a b c:Fin 3)(ab:a≠b)(ac:a≠c)(bc:b≠c):Renumber 3:=by
  let f(i:Fin 3):=if i=0 then a else if i=1 then b else c
  have f0:f 0=a:=rfl;have f1:f 1=b:=rfl;have f2:f 2=c:=rfl
  have inj(i j:Fin 3)(eq:f i=f j):i=j:=by
    rcases finThree i with rfl|rfl|rfl <;> rcases finThree j with rfl|rfl|rfl <;> grind
  have nd:=mapDistinct inj (finiteHost 3).nd
  have all:=fullBySize nd (finiteHost 3).nd (fun i _=>(finiteHost 3).full i) (by simp)
  exact ⟨f,inj,fun i=>by obtain ⟨j,_,h⟩:=List.mem_map.mp (all i ((finiteHost 3).full i));exact ⟨j,h⟩⟩
def arrangerL (M:MatchingSlots F k)(ρ:Renumber k)(flip:Fin k→Bool)(i:Fin k):V:=
  if flip i then M.right (ρ.f i) else M.left (ρ.f i)
def arrangerR (M:MatchingSlots F k)(ρ:Renumber k)(flip:Fin k→Bool)(i:Fin k):V:=
  if flip i then M.left (ρ.f i) else M.right (ρ.f i)
def rearrange (M:MatchingSlots F k)(sf:Simple F)(ρ:Renumber k)(flip:Fin k→Bool):MatchingSlots F k:=by
  let l:=arrangerL M ρ flip;let r:=arrangerR M ρ flip
  have el(i:Fin k):endpoint M (ρ.f i) (l i):=by cases b:flip i <;> simp [l,arrangerL,b,endpoint]
  have er(i:Fin k):endpoint M (ρ.f i) (r i):=by cases b:flip i <;> simp [r,arrangerR,b,endpoint]
  refine ⟨l,r,fun i j e=>ρ.inj _ _ (idxUnique M (el i) (e ▸ el j)),fun i j e=>ρ.inj _ _ (idxUnique M (er i) (e ▸ er j)),?_,?_⟩
  · intro i j eq;have ij:=ρ.inj _ _ (idxUnique M (el i) (eq ▸ er j));subst j
    cases b:flip i <;> simp [l,r,arrangerL,arrangerR,b,M.dis,Ne.symm (M.dis (ρ.f i) (ρ.f i))] at eq
  · intro i;cases b:flip i <;> simp [l,r,arrangerL,arrangerR,b,M.edge,sf.2 _ _ (M.edge (ρ.f i))]
theorem arrPair (M:MatchingSlots F k)(sf:Simple F)(ρ:Renumber k)(flip:Fin k→Bool)(i:Fin k)(x y:V):
    Pair ((rearrange M sf ρ flip).left i) ((rearrange M sf ρ flip).right i) x y ↔ Pair (M.left (ρ.f i)) (M.right (ρ.f i)) x y:=by
  change Pair (arrangerL ..) (arrangerR ..) x y ↔ _
  cases b:flip i <;> simp [arrangerL,arrangerR,b,Pair,or_comm]
theorem arrMate (M:MatchingSlots F k)(sf:Simple F)(ρ:Renumber k)(flip:Fin k→Bool)(x y:V):
    mate (rearrange M sf ρ flip) x y ↔ mate M x y:=by
  constructor
  · rintro ⟨i,m⟩;exact ⟨ρ.f i,(arrPair ..).mp m⟩
  · rintro ⟨j,h⟩;obtain ⟨i,rfl⟩:=ρ.onto j;exact ⟨i,(arrPair ..).mpr h⟩
theorem wildSimple {R B:Graph V}(o:Old F R B):Simple F:=by
  refine ⟨fun x h=>o.1.1 _ ((o.2.2.2 _ _).mp h).1,?_⟩
  intro x y e;obtain ⟨r,b⟩:=(o.2.2.2 _ _).mp e;exact (o.2.2.2 _ _).mpr ⟨o.1.2 _ _ r,o.2.1.2 _ _ b⟩
#print axioms arrPair
#print axioms arrMate
end A5.Equality
