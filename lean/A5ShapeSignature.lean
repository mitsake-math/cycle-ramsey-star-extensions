import A5FiniteGraphLiteral
namespace A5.FiniteCheck
open Components Equality
set_option linter.unusedSectionVars false
def sumOn{V:Type}(H:Host V)(f:V→Nat):Nat:=(H.all.map f).sum
theorem hostPerm{V W:Type}[DecidableEq W](H:Host V)(J:Host W)(e:Relabel V W):(H.all.map e.f).Perm J.all:=by
  have nd:=mapDistinct e.inj H.nd
  have l:H.all.map e.f⊆J.all:=fun {_} _=>J.full _
  have r:J.all⊆H.all.map e.f:=by intro x _;obtain ⟨y,h⟩:=e.onto x;exact List.mem_map.mpr ⟨y,H.full _,h⟩
  exact permSameLength nd l (Nat.le_antisymm (size_le nd l) (size_le J.nd r))
theorem sumPerm{A:Type}{l t:List A}(perm:l.Perm t)(f:A→Nat):(l.map f).sum=(t.map f).sum:=by
  induction perm with|nil=>rfl|cons x _ ih=>simp [ih]|swap a b t=>simp [Nat.add_left_comm]|trans _ _ h j=>exact h.trans j
theorem sumTransport{V W:Type}[DecidableEq W](H:Host V)(J:Host W)(e:Relabel V W)(f:V→Nat)(g:W→Nat)(h:∀x,f x=g (e.f x)):
    sumOn H f=sumOn J g:=by
  unfold sumOn;rw [←sumPerm (hostPerm H J e) g,List.map_map];apply congrArg List.sum
  exact List.map_inj_left.mpr (fun x _=>h x)
def degB{V:Type}(H:Host V)(g:BGraph V)(x:V):Nat:=sumOn H (fun y=>if g x y then 1 else 0)
def nearCode{V:Type}(H:Host V)(g:BGraph V)(x:V):Nat:=sumOn H (fun y=>if g x y then 2^(degB H g y) else 0)
def shapeSig{V:Type}(H:Host V)(g:BGraph V):Nat:=sumOn H (fun x=>(nearCode H g x)^2)
theorem signatureInvariant{V W:Type}[DecidableEq W](H:Host V)(J:Host W)(e:Relabel V W)(g:BGraph V)(f:BGraph W)
    (pres:Preserves e (rel g) (rel f)):shapeSig H g=shapeSig J f:=by
  have eq(x y:V):g x y=f (e.f x) (e.f y):=Bool.eq_iff_iff.mpr (pres x y)
  have d(x:V):degB H g x=degB J f (e.f x):=sumTransport H J e _ _ (fun y=>by rw [eq])
  have near(x:V):nearCode H g x=nearCode J f (e.f x):=sumTransport H J e _ _ (fun y=>by rw [eq,d])
  exact sumTransport H J e _ _ (fun x=>congrArg (·^2) (near x))
def literalSig(N:Nat)(p:List Nat×Nat×Nat):Nat:=shapeSig (finiteHost N) (fromBits N p.1)
def NonIsomorphic (N:Nat)(p q:List Nat×Nat×Nat):Prop:=
  ¬∃e:Relabel (Fin N) (Fin N),Preserves e (rel (fromBits N p.1)) (rel (fromBits N q.1))
theorem signatureDistinct(N:Nat)(L:List (List Nat×Nat×Nat))(nd:(L.map (literalSig N)).Nodup):L.Pairwise (NonIsomorphic N):=by
  apply (List.pairwise_map.mp nd).imp
  intro p q ne; rintro ⟨e,pr⟩;exact ne (signatureInvariant (finiteHost N) (finiteHost N) e _ _ pr)
#print axioms signatureInvariant
#print axioms signatureDistinct
end A5.FiniteCheck
