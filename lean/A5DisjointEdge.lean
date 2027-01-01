import A5LeafCoreCount
namespace A5.Components
variable {V:Type} [DecidableEq V]
def EdgeOnBlock(G:Graph V)(S:List V)(a b:V):Prop:=G a b ∧ ConnectedOn G S ∧
  ∀x y,G x y→Pair a b x y ∨ (x∈S ∧ y∈S)
omit [DecidableEq V] in
theorem separateLeaves{G:Graph V}(sg:Simple G){S:List V}{a b:V}(ao:a∉S)(bo:b∉S)(h:EdgeOnBlock G S a b):
    (∀z,G a z→z=b) ∧ (∀z,G b z→z=a):=by
  have ne:a≠b:=fun e=>sg.1 _ (e ▸ h.1)
  constructor
  · intro z e;rcases h.2.2 _ _ e with (p|p)|p;exact p.2;exact False.elim (ne p.1);exact False.elim (ao p.1)
  · intro z e;rcases h.2.2 _ _ e with (p|p)|p;exact False.elim (ne p.1.symm);exact p.2;exact False.elim (bo p.1)
theorem seperateUnique{G:Graph V}(sg:Simple G){S:List V}(nd:S.Nodup)(lg:3≤S.length){a b x y:V}
    (h:EdgeOnBlock G S a b)(lx:LeafAt G x)(ly:LeafAt G y)(e:G x y):Pair a b x y:=by
  rcases h.2.2 x y e with p|p;exact p
  exact False.elim (leavesNonadjacent sg nd lg h.2.1 p.1 lx ly e)
theorem blockDrop{G:Graph V}(sg:Simple G){S:List V}{a b:V}(ao:a∉S)(bo:b∉S)(h:EdgeOnBlock G S a b):
    Simple (dropEdge G a b) ∧ Supported (dropEdge G a b) S ∧ ConnectedOn (dropEdge G a b) S:=by
  have lf:=(separateLeaves sg ao bo h).1
  exact ⟨simpleDrop sg _ _,fun x y e=>(h.2.2 _ _ e.1).resolve_left e.2,(leafResidual sg h.1 lf ao h.2.1).2⟩
omit [DecidableEq V] in
theorem blockAdd{G:Graph V}(sg:Simple G){S:List V}(su:Supported G S)(co:ConnectedOn G S){a b:V}(ne:a≠b):
    Simple (addMate a b G) ∧ EdgeOnBlock (addMate a b G) S a b:=by
  have simple:Simple (addMate a b G):=by
    constructor
    · rintro x (p|p);rcases p with ⟨m,n⟩|⟨m,n⟩;exact ne (m.symm.trans n);exact ne (n.symm.trans m);exact sg.1 _ p
    · rintro x y (p|p);exact .inl ((ColourWords.hitSymm x y (a,b)).mp p);exact .inr (sg.2 _ _ p)
  exact ⟨simple,.inl (.inl ⟨rfl,rfl⟩),fun f inv=>co f (fun x y e=>inv x y (.inr e)),fun x y p=>p.elim Or.inl (fun e=>.inr (su x y e))⟩
theorem edgeOnSupport{G:Graph V}(sg:Simple G){S:List V}(nd:S.Nodup)(sz:2≤S.length){a b:V}(h:EdgeOnBlock G S a b):
    ∀x,Active G x ↔ x∈a::b::S:=by
  have ac:=connectedNoIsolated sg nd sz h.2.1
  intro x;constructor
  · rintro ⟨y,e⟩;rcases h.2.2 _ _ e with (p|p)|p
    · exact List.mem_cons.mpr (.inl p.1)
    · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl p.1))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p.1)
  · intro m;rcases List.mem_cons.mp m with rfl|m;exact ⟨b,h.1⟩
    rcases List.mem_cons.mp m with rfl|m;exact ⟨a,sg.2 _ _ h.1⟩;exact ac x m
theorem familyBlock{S:List V}(nd:S.Nodup)(pos:0<S.length){a b:V}(ao:a∉S)(bo:b∉S)(ne:a≠b):
    ∃F:List (Graph V),F.Nodup ∧ F.length=ordinaryC S.length ∧ ∀G,G∈F ↔ Simple G ∧ EdgeOnBlock G S a b:=by
  cases S with
  | nil=>simp at pos
  | cons z l=>
    let B:=connectedGraphs z l nd
    let F:=B.map (addMate a b)
    obtain ⟨n,sz⟩:=ordinaryConnectedCount z l nd
    have ix(G:Graph V):G∈B ↔ Simple G ∧ Supported G (z::l) ∧ ConnectedOn G (z::l):=connectedGraphsIff z l nd G
    have f:F.Nodup:=by
      apply List.pairwise_map.mpr;apply n.imp_of_mem;intro x y mx my no eq;apply no
      have q:=congrArg (fun G=>dropEdge G a b) eq
      change dropEdge (addMate a b x) a b=dropEdge (addMate a b y) a b at q
      rwa [graftErase ao ((ix _).mp mx).2.1,graftErase ao ((ix _).mp my).2.1] at q
    refine ⟨F,f,by simpa [F,B] using sz,?_⟩;intro G;constructor
    · intro m;obtain ⟨R,r,rfl⟩:=List.mem_map.mp m;obtain ⟨s,su,co⟩:=(ix _).mp r;exact blockAdd s su co ne
    · rintro ⟨s,p⟩;exact List.mem_map.mpr ⟨_,(ix _).mpr (blockDrop s ao bo p),removeAdd s p.1⟩
#print axioms familyBlock
end A5.Components
