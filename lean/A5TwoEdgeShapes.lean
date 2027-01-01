import A5LeafShapes
namespace A5.Components
variable {V:Type} [DecidableEq V]
/-- A connected core and exactly the two specified edges off it; isolated host labels are immaterial. -/
def CoreTwo (G:Graph V)(k:Nat)(a b c d:V):Prop:=∃l:List V,l.Nodup ∧ l.length=k-1 ∧
  a∉l ∧ b∉l ∧ c∉l ∧ d∉l ∧ G a b ∧ G c d ∧ ConnectedOn G l ∧
  ∀x y,G x y→Pair a b x y ∨ Pair c d x y ∨ (x∈l ∧ y∈l)
def PathSlot(G:Graph V)(k:Nat):Prop:=∃a b c,a≠c ∧ CoreTwo G k a b b c
def DoubleEdgeSlot(G:Graph V)(k:Nat):Prop:=∃a b c d,a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ CoreTwo G k a b c d
omit [DecidableEq V] in
theorem swapCoreTwo{G:Graph V}(sg:Simple G){k:Nat}{a b c d:V}(w:CoreTwo G k a b c d):CoreTwo G k a b d c:=by
  obtain ⟨l,nd,le,ao,bo,co,doff,e,g,h,cl⟩:=w
  refine ⟨l,nd,le,ao,bo,doff,co,e,sg.2 _ _ g,h,?_⟩
  intro x y xy;rcases cl x y xy with e|e|e
  · exact .inl e
  · exact .inr (.inl (e.elim Or.inr Or.inl))
  · exact .inr (.inr e)
theorem residualTwo{G:Graph V}{k:Nat}{a b c d:V}(ac:a≠c)(ad:a≠d)(w:CoreTwo G k a b c d):TestB G k:=by
  classical
  obtain ⟨l,nd,le,ao,bo,co,doff,e,g,h,cl⟩:=w
  refine ⟨a,b,c,d,l,nd,le,ao,bo,co,doff,ac,ad,e,g,?_,?_⟩
  · intro x y xy;rcases cl x y xy.1.1 with p|p|p
    · exact False.elim (xy.1.2 p)
    · exact False.elim (xy.2 p)
    · exact p
  · intro f inv i j mi mj
    let t:=fun x=>if x∈l then f x else f a
    have same:Invariant G t:=by
      intro x y xy;rcases cl x y xy with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|p
      · simp [t,ao,bo]
      · simp [t,ao,bo]
      · simp [t,co,doff]
      · simp [t,co,doff]
      · simp only [t,if_pos p.1,if_pos p.2];apply inv;refine ⟨⟨xy,?_⟩,?_⟩
        · exact fun z=>z.elim (fun u=>ao (u.1 ▸ p.1)) (fun u=>bo (u.1 ▸ p.1))
        · exact fun z=>z.elim (fun u=>co (u.1 ▸ p.1)) (fun u=>doff (u.1 ▸ p.1))
    simpa [t,mi,mj] using h t same i j mi mj
theorem testBShapes{G:Graph V}(sg:Simple G)(k:Nat):TestB G k ↔ PathSlot G k ∨ DoubleEdgeSlot G k:=by
  classical
  constructor
  · rintro ⟨a,b,c,d,l,nd,le,ao,bo,co,doff,ac,ad,e,g,su,con⟩
    have w:CoreTwo G k a b c d:=by
      refine ⟨l,nd,le,ao,bo,co,doff,e,g,?_,?_⟩
      · intro f h;exact con f (fun x y z=>h x y z.1.1)
      · intro x y xy;by_cases o:Pair a b x y;exact .inl o
        by_cases q:Pair c d x y;exact .inr (.inl q)
        exact .inr (.inr (su x y ⟨⟨xy,o⟩,q⟩))
    by_cases bc:b=c
    · subst c;exact .inl ⟨a,b,d,ad,w⟩
    by_cases bd:b=d
    · subst d;exact .inl ⟨a,b,c,ac,swapCoreTwo sg w⟩
    · exact .inr ⟨a,b,c,d,ac,ad,bc,bd,w⟩
  · rintro (⟨a,b,c,ac,w⟩|⟨a,b,c,d,ac,ad,_,_,w⟩)
    · have edge:G a b:=by obtain ⟨_,_,_,_,_,_,_,e,_⟩:=w;exact e
      exact residualTwo (fun e=>sg.1 _ (e ▸ edge)) ac w
    · exact residualTwo ac ad w
#print axioms testBShapes
end A5.Components
