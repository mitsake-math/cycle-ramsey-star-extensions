import A5MatchingOrbitCount
namespace A5.BridgeTree
open Components
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
def Stable (G:Graph V)(r x:V):Prop:=∀a b,Walk (dropEdge G a b) r x
def attachment (G:Graph V)(K Y:List V)(x a u:V):Prop:=
  a∈Y ∧ u∈K ∧ G a u ∧ Walk (OnSet G Y) x a
structure Branches (G:Graph V)(K Y:List V):Prop where
  exists_attach:∀x,x∈Y → ∃a u,attachment G K Y x a u
  unique_attach:∀a b u v,a∈Y → b∈Y → u∈K → v∈K → G a u → G b v → Walk (OnSet G Y) a b → a=b ∧ u=v

theorem attachOfConnected {G:Graph V}(sg:Simple G){S K Y:List V}(sp:Supported G S)
    (con:ConnectedOn G S){r:V}(mr:r∈K)(sub:K⊆S)(y:∀x,x∈Y ↔ x∈S ∧ x∉K)
    {x:V}(mx:x∈Y):∃a u,attachment G K Y x a u:=by
  have w:Walk G r x:=(connectedIff sg S).mp con _ _ (sub mr) ((y x).mp mx).1
  have keep {t:V}(p:Walk G r t):t∈K ∨ ∃a u,attachment G K Y t a u:=by
    induction p with
    | refl=>exact .inl mr
    | @step i j p e ih=>
      by_cases jk:j∈K
      · exact .inl jk
      have jy: j∈Y:=(y _).mpr ⟨(sp _ _ e).2,jk⟩
      rcases ih with ik|⟨a,u,ay,uk,au,iw⟩
      · exact .inr ⟨j,i,jy,ik,sg.2 _ _ e,.refl⟩
      by_cases ik:i∈K
      · exact .inr ⟨j,i,jy,ik,sg.2 _ _ e,.refl⟩
      have iy:i∈Y:=(y _).mpr ⟨(sp _ _ e).1,ik⟩
      exact .inr ⟨a,u,ay,uk,au,Walk.concat (.step .refl ⟨jy,iy,sg.2 _ _ e⟩) iw⟩
  exact (keep w).resolve_left ((y _).mp mx).2

theorem separatedPair{a b x y u v:V}(p:Pair a b x y)(q:Pair a b u v):
    Pair x y u v:=by unfold Pair at *;grind
theorem uniqueToStable {G:Graph V}(sg:Simple G){r:V}{S K Y:List V}
    (ks:∀x,x∈K ↔ x∈S ∧ Stable G r x)(ys:∀x,x∈Y ↔ x∈S ∧ x∉K)
    {a b u v:V}(ay:a∈Y)(_by':b∈Y)(uk:u∈K)(vk:v∈K)(au:G a u)(bv:G b v)
    (w:Walk (OnSet G Y) a b):a=b ∧ u=v:=by
  classical
  apply Classical.byContradiction;intro ne
  have ny:∀z,z∈Y → z∉K:=fun z m=>((ys _).mp m).2
  apply ny a ay
  apply (ks a).mpr;refine ⟨((ys a).mp ay).1,?_⟩
  intro i j;by_cases cut:Pair i j u a
  · have bv':¬Pair i j v b:=by
      intro p;have f:=separatedPair cut p;rcases f with ⟨vu,ba⟩|⟨va,_⟩
      · exact ne ⟨ba.symm,vu.symm⟩
      · exact ny _ ay (va ▸ vk)
    have path:Walk (dropEdge G i j) b a:=by
      apply Components.walkMap _ (w.flip (simpleOnSet sg Y))
      intro x y e;refine ⟨e.2.2,?_⟩;intro p
      rcases separatedPair cut p with ⟨xu,_⟩|⟨_,yu⟩
      · exact ny x e.1 (xu ▸ uk)
      · exact ny y e.2.1 (yu ▸ uk)
    exact (Walk.step (((ks _).mp vk).2 i j) ⟨sg.2 _ _ bv,bv'⟩).concat path
  exact .step (((ks _).mp uk).2 i j) ⟨sg.2 _ _ au,cut⟩

theorem canonicalBranches {G:Graph V}(sg:Simple G){r:V}{S K Y:List V}(sp:Supported G S)
    (conn:ConnectedOn G S)(mr:r∈S)(ks:∀x,x∈K ↔ x∈S ∧ Stable G r x)(ys:∀x,x∈Y ↔ x∈S ∧ x∉K):
    Branches G K Y:=by
  have root:r∈K:=(ks _).mpr ⟨mr,fun _ _=>.refl⟩
  exact ⟨fun _ m=>attachOfConnected sg sp conn root (fun x h=>((ks x).mp h).1) ys m,
    fun _ _ _ _ a b u v e f w=>uniqueToStable sg ks ys a b u v e f w⟩

theorem retractWalk {A B:Type}{G:Graph A}{D:Graph B}(f:A→B)(step:∀x y,G x y → f x=f y ∨ D (f x) (f y))
    {x y:A}(h:Walk G x y):Walk D (f x) (f y):=by
  induction h with
  | refl=>exact .refl
  | step h e ih=>rcases step _ _ e with eq|edge;exact eq ▸ ih;exact .step ih edge

theorem simpleDrop {G:Graph V}(sg:Simple G)(a b:V):Simple (dropEdge G a b):=by
  refine ⟨fun x e=>sg.1 x e.1,?_⟩;rintro i j ⟨h,n⟩;exact ⟨sg.2 _ _ h,fun e=>n (e.elim (fun w=>.inr w.symm) (fun w=>.inl w.symm))⟩

theorem stableOfRobust {G:Graph V}(sg:Simple G){K:List V}(conn:ConnectedOn G K)(nb:¬HasBridge G)
    {r x:V}(mr:r∈K)(mx:x∈K):Stable G r x:=by
  intro a b;have t:Walk G r x:=(connectedIff sg _).mp conn _ _ mr mx
  clear mx;induction t with
  | refl=>exact .refl
  | @step i j _ e ih=>
    by_cases p:Pair a b i j
    · have alt:Walk (dropEdge G i j) i j:=Classical.byContradiction (fun n=>nb ⟨i,j,(bridgeIff sg i j).mpr ⟨e,n⟩⟩)
      apply ih.concat;exact Components.walkMap (fun _ _ h=>⟨h.1,fun q=>h.2 (separatedPair p q)⟩) alt
    · exact .step ih ⟨e,p⟩
#print axioms uniqueToStable
#print axioms canonicalBranches
#print axioms stableOfRobust
end A5.BridgeTree
