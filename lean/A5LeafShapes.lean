import A5ThreeSpectrum
namespace A5.Components
variable {V:Type} [DecidableEq V]
/-- A connected (k+1)-vertex core with a vertex of degree one. Other host labels are isolated. -/
def LeafCore (G:Graph V)(k:Nat):Prop:=∃(a b:V)(l:List V),l.Nodup ∧ l.length=k ∧ a∉l ∧ b∈l ∧ G a b ∧
  (∀y,G a y→y=b) ∧ Supported G (a::l) ∧ ConnectedOn G (a::l)
/-- A connected k-vertex core and a disjoint copy of K₂. Other host labels are isolated. -/
def CoreAndEdge(G:Graph V)(k:Nat):Prop:=∃(a b:V)(l:List V),l.Nodup ∧ l.length=k ∧ a∉l ∧ b∉l ∧
  G a b ∧ (∀x y,G x y→Pair a b x y ∨ (x∈l ∧ y∈l)) ∧ ConnectedOn G l
theorem leafResidual{G:Graph V}(sg:Simple G){a b:V}(edge:G a b)(leaf:∀y,G a y→y=b){l:List V}(off:a∉l)
    (con:ConnectedOn G l):Bridge G a b ∧ ConnectedOn (dropEdge G a b) l:=by
  classical
  have ne:a≠b:=fun h=>sg.1 _ (h ▸ edge)
  have dx(x y:V)(e:dropEdge G a b x y):x≠a ∧ y≠a:=by
    constructor
    · intro h;subst x;exact e.2 (.inl ⟨rfl,leaf _ e.1⟩)
    · intro h;subst y;exact e.2 (.inr ⟨leaf _ (sg.2 _ _ e.1),rfl⟩)
  refine ⟨⟨edge,fun x=>if x=a then a else b,?_,?_⟩,?_⟩
  · intro x y e;simp [(dx x y e).1,(dx x y e).2]
  · simpa [Ne.symm ne] using ne
  · intro f inv i j mi mj
    let g:=fun x=>if x=a then f b else f x
    have ig:Invariant G g:=by
      intro x y e;by_cases xa:x=a
      · subst x;rw [leaf y e];simp [g,Ne.symm ne]
      by_cases ya:y=a
      · subst y;rw [leaf x (sg.2 _ _ e)];simp [g,Ne.symm ne]
      simp only [g,if_neg xa,if_neg ya];apply inv;refine ⟨e,?_⟩
      exact fun h=>h.elim (fun p=>xa p.1) (fun p=>ya p.2)
    simpa [g,show i≠a from fun e=>off (e ▸ mi),show j≠a from fun e=>off (e ▸ mj)] using con g ig i j mi mj
theorem testAShapes{G:Graph V}(sg:Simple G)(k:Nat):TestA G k ↔ LeafCore G k ∨ CoreAndEdge G k:=by
  classical
  constructor
  · rintro ⟨x,y,l,br,nd,le,su,co⟩
    have orient:∃a b,Bridge G a b ∧ a∉l ∧ Supported (dropEdge G a b) l ∧ ConnectedOn (dropEdge G a b) l:=by
      by_cases xm:x∈l
      · have ym:y∉l:=fun m=>br.2.choose_spec.2 (co _ br.2.choose_spec.1 x y xm m)
        have sw:dropEdge G y x=dropEdge G x y:=by funext i j;apply propext;simp only [dropEdge,Pair,or_comm]
        refine ⟨y,x,⟨sg.2 _ _ br.1,br.2.choose,by simpa only [sw] using br.2.choose_spec.1,Ne.symm br.2.choose_spec.2⟩,ym,by simpa only [sw] using su,by simpa only [sw] using co⟩
      · exact ⟨x,y,br,xm,su,co⟩
    obtain ⟨a,b,br,off,su,co⟩:=orient
    have split(x y:V)(e:G x y):Pair a b x y ∨ (x∈l ∧ y∈l):=by
      by_cases p:Pair a b x y;exact .inl p;exact .inr (su _ _ ⟨e,p⟩)
    have core:ConnectedOn G l:=by
      intro f inv;exact co f (fun i j e=>inv i j e.1)
    by_cases bm:b∈l
    · apply Or.inl;refine ⟨a,b,l,nd,le,off,bm,br.1,?_,?_,?_⟩
      · intro y e;rcases split a y e with (p|p)|p
        · exact p.2
        · exact False.elim (sg.1 _ (p.1 ▸ br.1))
        · exact False.elim (off p.1)
      · intro x y e;rcases split x y e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|p
        · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ bm⟩
        · exact ⟨List.mem_cons_of_mem _ bm,List.mem_cons_self⟩
        · exact ⟨List.mem_cons_of_mem _ p.1,List.mem_cons_of_mem _ p.2⟩
      · intro f inv i j mi mj
        have same(q:V)(m:q∈a::l):f q=f b:=by
          rcases List.mem_cons.mp m with rfl|m;exact inv _ _ br.1;exact core f inv _ _ m bm
        exact (same i mi).trans (same j mj).symm
    · exact .inr ⟨a,b,l,nd,le,off,bm,br.1,split,core⟩
  · rintro (⟨a,b,l,nd,le,off,bm,e,leaf,sup,con⟩|⟨a,b,l,nd,le,off,boff,e,cl,con⟩)
    · have sub:ConnectedOn G l:=fun f h i j ix jx=>con f h i j (List.mem_cons_of_mem _ ix) (List.mem_cons_of_mem _ jx)
      obtain ⟨br,co⟩:=leafResidual sg e leaf off sub;refine ⟨a,b,l,br,nd,le,?_,co⟩
      intro i j h;obtain ⟨mi,mj⟩:=sup _ _ h.1
      constructor
      · rcases List.mem_cons.mp mi with rfl|m
        · exact False.elim (h.2 (.inl ⟨rfl,leaf _ h.1⟩))
        · exact m
      · rcases List.mem_cons.mp mj with rfl|m
        · exact False.elim (h.2 (.inr ⟨leaf _ (sg.2 _ _ h.1),rfl⟩))
        · exact m
    · have leaf(y:V)(f:G a y):y=b:=by
        rcases cl a y f with (p|p)|p;exact p.2;exact False.elim (sg.1 _ (p.1 ▸ e));exact False.elim (off p.1)
      obtain ⟨br,co⟩:=leafResidual sg e leaf off con
      exact ⟨a,b,l,br,nd,le,fun i j h=>(cl i j h.1).resolve_left h.2,co⟩
#print axioms testAShapes
end A5.Components
