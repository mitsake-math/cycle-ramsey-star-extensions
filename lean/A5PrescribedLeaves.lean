import A5TwoEdgeShapes
namespace A5.Components
variable {V:Type} [DecidableEq V]
def LeafAt(G:Graph V)(x:V):Prop:=∃y,G x y ∧ ∀z,G x z→z=y
def CoreCut(G:Graph V)(L:List V):Graph V:=fun x y=>x∉L ∧ y∉L ∧ G x y
theorem leavesNonadjacent{G:Graph V}(sg:Simple G){S:List V}(nd:S.Nodup)(large:3≤S.length)(con:ConnectedOn G S)
    {a b:V}(ma:a∈S)(la:LeafAt G a)(lb:LeafAt G b):¬G a b:=by
  classical
  intro e
  obtain ⟨ya,_,sa⟩:=la;obtain ⟨yb,_,sb⟩:=lb
  have ab:=sa b e;have ba:=sb a (sg.2 _ _ e)
  have ext:∃z,z∈S ∧ z≠a ∧ z≠b:=by
    apply Classical.byContradiction;intro no
    have sub:S⊆[a,b]:=by
      intro z m;by_cases h:z=a;exact List.mem_cons.mpr (.inl h)
      by_cases j:z=b;simp [j]
      exact False.elim (no ⟨z,m,h,j⟩)
    have bound:=size_le nd sub;change S.length≤2 at bound;omega
  obtain ⟨z,mz,za,zb⟩:=ext
  let t:=fun x=>if x=a ∨ x=b then a else z
  have side(x y:V)(xy:G x y)(i:x=a ∨ x=b):y=a ∨ y=b:=by
    rcases i with rfl|rfl;exact .inr ((sa _ xy).trans ab.symm);exact .inl ((sb _ xy).trans ba.symm)
  have inv:Invariant G t:=by
    intro x y xy;by_cases h:x=a ∨ x=b
    · simp [t,h,side x y xy h]
    · have no:¬(y=a ∨ y=b):=fun j=>h (side y x (sg.2 _ _ xy) j);simp [t,h,no]
  have bad:=con t inv a z ma mz;exact za (by simpa [t,za,zb] using bad.symm)
theorem prescribedNeighbours{G:Graph V}(sg:Simple G){L T:List V}(nd:(L++T).Nodup)(large:3≤(L++T).length)
    (su:Supported G (L++T))(co:ConnectedOn G (L++T))(le:∀x,x∈L→LeafAt G x):
     ∀x,x∈L→∃y,y∈T ∧ y∉L ∧ G x y ∧ ∀z,G x z→z=y:=by
  intro x mx;obtain ⟨y,e,uni⟩:=le x mx
  have my:y∉L:=fun m=>leavesNonadjacent sg nd large co (List.mem_append_left _ mx) (le x mx) (le y m) e
  exact ⟨y,(List.mem_append.mp (su _ _ e).2).resolve_left my,my,e,uni⟩
theorem leafCoreCut{G:Graph V}(sg:Simple G){L T:List V}(nd:(L++T).Nodup)(large:3≤(L++T).length)
    (su:Supported G (L++T))(co:ConnectedOn G (L++T))(le:∀x,x∈L→LeafAt G x):
    Simple (CoreCut G L) ∧ Supported (CoreCut G L) T ∧ ConnectedOn (CoreCut G L) T:=by
  classical
  have nb:=prescribedNeighbours sg nd large su co le
  have dis(x:V)(m:x∈T):x∉L:=fun q=>(List.pairwise_append.mp nd).2.2 x q x m rfl
  refine ⟨⟨fun _ e=>sg.1 _ e.2.2,fun _ _ e=>⟨e.2.1,e.1,sg.2 _ _ e.2.2⟩⟩,?_,?_⟩
  · intro x y xy;have s:=su x y xy.2.2
    exact ⟨(List.mem_append.mp s.1).resolve_left xy.1,(List.mem_append.mp s.2).resolve_left xy.2.1⟩
  · intro f inv x y mx my
    let g:=fun v=>if m:v∈L then f (nb v m).choose else f v
    have gi:Invariant G g:=by
      intro a b ab
      by_cases aL:a∈L
      · have q:=(nb a aL).choose_spec;have eq:=q.2.2.2 b ab
        have bo:b∉L:=eq ▸ q.2.1;simp only [g,dif_pos aL,dif_neg bo];exact congrArg f eq.symm
      by_cases bL:b∈L
      · have q:=(nb b bL).choose_spec;have eq:=q.2.2.2 a (sg.2 _ _ ab)
        simp only [g,dif_pos bL,dif_neg aL];exact congrArg f eq
      · simp only [g,dif_neg aL,dif_neg bL];exact inv a b ⟨aL,bL,ab⟩
    simpa [g,dis x mx,dis y my] using co g gi x y (List.mem_append_right _ mx) (List.mem_append_right _ my)
#print axioms leavesNonadjacent
#print axioms leafCoreCut
end A5.Components
