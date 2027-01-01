import A5BridgeRootCanonical
namespace A5.BridgeTree
open Components TCount
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
abbrev Marks (V:Type):=Graph V × Graph V
structure Marked (K Y:List V)(m:Marks V):Prop where
  simple:Simple m.1
  supp:Supported m.1 Y
  cross:∀x u,m.2 x u → x∈Y ∧ u∈K
  exists_mark:∀x,x∈Y → ∃y u,m.2 y u ∧ Walk m.1 x y
  uniq:∀y z u v,m.2 y u → m.2 z v → Walk m.1 y z → y=z ∧ u=v
def extract (G:Graph V)(K Y:List V):Marks V:=(OnSet G Y,fun x u=>x∈Y ∧ u∈K ∧ G x u)
def assemble (L:Graph V)(m:Marks V):Graph V:=fun x y=>L x y ∨ m.1 x y ∨ m.2 x y ∨ m.2 y x
theorem markOf {G:Graph V}(s:Simple G){K Y:List V}(b:Branches G K Y):Marked K Y (extract G K Y):=by
  refine ⟨simpleOnSet s _,fun _ _ e=>⟨e.1,e.2.1⟩,fun _ _ e=>⟨e.1,e.2.1⟩,?_,?_⟩
  · intro x hx;obtain ⟨a,u,m,n,e,w⟩:=b.exists_attach x hx;exact ⟨a,u,⟨m,n,e⟩,w⟩
  · intro a b' u v e f w;exact b.unique_attach a b' u v e.1 f.1 e.2.1 f.2.1 e.2.2 f.2.2 w
theorem assemblyProjections {L:Graph V}{K Y:List V}(sep:∀x,x∈Y→x∉K)(su:Supported L K)
    {m:Marks V}(h:Marked K Y m):
    OnSet (assemble L m) K=L ∧ extract (assemble L m) K Y=m:=by
  have all(x y:V):assemble L m x y ↔ L x y ∨ m.1 x y ∨ m.2 x y ∨ m.2 y x:=Iff.rfl
  constructor
  · funext x y;apply propext;constructor
    · rintro ⟨xk,yk,e⟩;rcases (all _ _).mp e with e|e|e|e
      · exact e
      · exact False.elim (sep _ (h.supp _ _ e).1 xk)
      · exact False.elim (sep _ (h.cross _ _ e).1 xk)
      · exact False.elim (sep _ (h.cross _ _ e).1 yk)
    · exact fun e=>⟨(su _ _ e).1,(su _ _ e).2,.inl e⟩
  · apply Prod.ext
    · funext x y;apply propext;constructor
      · rintro ⟨xq,yq,e⟩;rcases (all _ _).mp e with e|e|e|e
        · exact False.elim (sep _ xq (su _ _ e).1)
        · exact e
        · exact False.elim (sep _ yq (h.cross _ _ e).2)
        · exact False.elim (sep _ xq (h.cross _ _ e).2)
      · exact fun e=>⟨(h.supp _ _ e).1,(h.supp _ _ e).2,.inr (.inl e)⟩
    · funext x y;apply propext;constructor
      · rintro ⟨xq,yk,e⟩;rcases (all _ _).mp e with e|e|e|e
        · exact False.elim (sep _ xq (su _ _ e).1)
        · exact False.elim (sep _ (h.supp _ _ e).2 yk)
        · exact e
        · exact False.elim (sep _ xq (h.cross _ _ e).2)
      · exact fun e=>⟨(h.cross _ _ e).1,(h.cross _ _ e).2,.inr (.inr (.inl e))⟩
theorem reassemble {G:Graph V}(sg:Simple G){S K:List V}(sp:Supported G S):
    assemble (OnSet G K) (extract G K (rest S K))=G:=by
  funext x y;apply propext;constructor
  · rintro (e|e|e|e);exact e.2.2;exact e.2.2;exact e.2.2;exact sg.2 _ _ e.2.2
  · intro e;obtain ⟨xm,ym⟩:=sp _ _ e;by_cases k:x∈K <;> by_cases l:y∈K
    · exact .inl ⟨k,l,e⟩
    · exact .inr (.inr (.inr ⟨restIff.mpr ⟨ym,l⟩,k,sg.2 _ _ e⟩))
    · exact .inr (.inr (.inl ⟨restIff.mpr ⟨xm,k⟩,l,e⟩))
    · exact .inr (.inl ⟨restIff.mpr ⟨xm,k⟩,restIff.mpr ⟨ym,l⟩,e⟩)
theorem branchesOfMarked {G:Graph V}{K Y:List V}(q:Marked K Y (extract G K Y)):Branches G K Y:=by
  constructor
  · intro x mx;obtain ⟨a,u,m,p⟩:=q.exists_mark x mx;exact ⟨a,u,m.1,m.2.1,m.2.2,p⟩
  · intro a b u v ay by' uk vk e f w;exact q.uniq _ _ _ _ ⟨ay,uk,e⟩ ⟨by',vk,f⟩ w
theorem assembledSound {K S:List V}(sub:K⊆S){L:Graph V}(sl:Simple L)(su:Supported L K)
    (rob:ConnectedOn L K ∧ ¬HasBridge L){m:Marks V}(mm:Marked K (rest S K) m):
    Simple (assemble L m) ∧ Supported (assemble L m) S ∧ Rooted (assemble L m) S K:=by
  have sep(x:V)(h:x∈rest S K):x∉K:=(restIff.mp h).2
  obtain ⟨left,right⟩:=assemblyProjections sep su mm
  have sy(x:V)(h:x∈rest S K):x∈S:=(restIff.mp h).1
  refine ⟨⟨?_,?_⟩,?_,⟨by rwa [left],branchesOfMarked (by rw [right];exact mm)⟩⟩
  · intro x; rintro (e|e|e|e)
    · exact sl.1 _ e
    · exact mm.simple.1 _ e
    · exact sep _ (mm.cross _ _ e).1 (mm.cross _ _ e).2
    · exact sep _ (mm.cross _ _ e).1 (mm.cross _ _ e).2
  · intro x y; rintro (e|e|e|e)
    · exact .inl (sl.2 _ _ e)
    · exact .inr (.inl (mm.simple.2 _ _ e))
    · exact .inr (.inr (.inr e))
    · exact .inr (.inr (.inl e))
  · intro x y;rintro (e|e|e|e)
    · exact ⟨sub (su _ _ e).1,sub (su _ _ e).2⟩
    · exact ⟨sy _ (mm.supp _ _ e).1,sy _ (mm.supp _ _ e).2⟩
    · exact ⟨sy _ (mm.cross _ _ e).1,sub (mm.cross _ _ e).2⟩
    · exact ⟨sub (mm.cross _ _ e).2,sy _ (mm.cross _ _ e).1⟩
#print axioms markOf
#print axioms assemblyProjections
#print axioms reassemble
#print axioms assembledSound
end A5.BridgeTree
