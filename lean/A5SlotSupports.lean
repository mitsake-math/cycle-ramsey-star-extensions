import A5SlotRank
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem twoSupport{G:Graph V}(sg:Simple G){S:List V}(nd:S.Nodup)(sz:2≤S.length)(co:ConnectedOn G S)
  {a b c d:V}(e:G a b)(g:G c d)(cl:∀x y,G x y→Pair a b x y ∨ Pair c d x y ∨ (x∈S ∧ y∈S)):
  ∀x,Active G x ↔ x=a ∨ x=b ∨ x=c ∨ x=d ∨ x∈S:=by
  have act:=connectedNoIsolated sg nd sz co
  intro x;constructor
  · rintro ⟨y,h⟩;rcases cl x y h with (p|p)|(p|p)|p
    · exact .inl p.1
    · exact .inr (.inl p.1)
    · exact .inr (.inr (.inl p.1))
    · exact .inr (.inr (.inr (.inl p.1)))
    · exact .inr (.inr (.inr (.inr p.1)))
  · rintro (rfl|rfl|rfl|rfl|m)
    · exact ⟨b,e⟩
    · exact ⟨a,sg.2 _ _ e⟩
    · exact ⟨d,g⟩
    · exact ⟨c,sg.2 _ _ g⟩
    · exact act _ m
theorem BShapeSizes(H:Host V){G:Graph V}(sg:Simple G)(k:Nat)(hk:3≤k):
    (PathSlot G k→(supportKey H.all G).length=k+2) ∧ (DoubleEdgeSlot G k→(supportKey H.all G).length=k+3):=by
  constructor
  · rintro ⟨a,b,c,ac,S,nd,len,ao,bo,_,cf,e,g,co,cl⟩
    have ab:a≠b:=fun z=>sg.1 _ (z ▸ e);have bc:b≠c:=fun z=>sg.1 _ (z ▸ g)
    have ns:(a::b::c::S).Nodup:=by simp [ao,bo,cf,ab,bc,ac,nd]
    have card:=exactSupportSize H ns (fun x=>by simpa only [List.mem_cons,or_self_left] using twoSupport sg nd (by omega) co e g cl x)
    simp only [List.length_cons] at card;omega
  · rintro ⟨a,b,c,d,ac,ad,bc,bd,S,nd,len,ao,bo,cf,df,e,g,co,cl⟩
    have ab:a≠b:=fun z=>sg.1 _ (z ▸ e);have cd:c≠d:=fun z=>sg.1 _ (z ▸ g)
    have ns:(a::b::c::d::S).Nodup:=by simp [ao,bo,cf,df,ab,cd,ac,ad,bc,bd,nd]
    have card:=exactSupportSize H ns (fun x=>by simpa only [List.mem_cons] using twoSupport sg nd (by omega) co e g cl x)
    simp only [List.length_cons] at card;omega
theorem pathExcludesIsolatedEdge{G:Graph V}(sg:Simple G){k:Nat}(hk:4≤k)(p:PathSlot G k)
  {x y:V}(lx:LeafAt G x)(ly:LeafAt G y):¬G x y:=by
  intro xy;obtain ⟨a,b,c,ac,S,nd,len,_,_,_,_,ab,bc,co,cl⟩:=p
  have nb:¬LeafAt G b:=by
    rintro ⟨v,_,uni⟩;exact ac ((uni a (sg.2 _ _ ab)).trans (uni c bc).symm)
  rcases cl x y xy with (⟨_,q⟩|⟨q,_⟩)|(⟨q,_⟩|⟨_,q⟩)|m
  · exact nb (q ▸ ly)
  · exact nb (q ▸ lx)
  · exact nb (q ▸ lx)
  · exact nb (q ▸ ly)
  · exact leavesNonadjacent sg nd (by omega) co m.1 lx ly xy
theorem disjointABShapes(H:Host V){G:Graph V}(sg:Simple G){k:Nat}(hk:4≤k):
    (TestA G k→¬PathSlot G k) ∧ (TestA G k→¬DoubleEdgeSlot G k) ∧ (PathSlot G k→¬DoubleEdgeSlot G k):=by
  have a:=AShapeSizes H sg k (by omega);have b:=BShapeSizes H sg k (by omega)
  refine ⟨?_,?_,?_⟩
  · intro t p;rcases (testAShapes sg k).mp t with l|c
    · have u:=a.1 l;have v:=b.1 p;omega
    · obtain ⟨u,v,S,_,_,uo,vo,e,cl,co⟩:=c
      have f:=separateLeaves sg uo vo (show EdgeOnBlock G S u v from ⟨e,co,cl⟩)
      exact pathExcludesIsolatedEdge sg hk p ⟨_,e,f.1⟩ ⟨_,sg.2 _ _ e,f.2⟩ e
  · intro t m;have r:=b.2 m;rcases (testAShapes sg k).mp t with x|x;have r':=a.1 x;omega;have r':=a.2 x;omega
  · intro p m;have u:=b.1 p;have v:=b.2 m;omega
#print axioms BShapeSizes
#print axioms disjointABShapes
end A5.Components
