import A5QuadrilateralTemplate
namespace A5.Quad
set_option grind.warning false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {V:Type} [DecidableEq V]
def MatchingPlusPath (F:Graph V):Prop:=Components.MatchingEdges F ∨
  ∃a b c:V,a≠b ∧ b≠c ∧ a≠c ∧ ∃M:Graph V,Simple M ∧ Components.MatchingEdges M ∧
    (∀i j,M i j → i∉[a,b,c] ∧ j∉[a,b,c]) ∧
    (∀i j,F i j ↔ M i j ∨ Pair a b i j ∨ Pair b c i j)

theorem motifOfLeaf {F:Graph V}(sf:Simple F)(h:LeafAndMatching F):MatchingPlusPath F:=by
  classical
  obtain ⟨v,one,off⟩:=h
  by_cases yes:Components.MatchingEdges F
  · exact .inl yes
  obtain ⟨x,a,b,xa,xb,ab⟩:∃x a b,F x a ∧ F x b ∧ a≠b:=by
    apply Classical.byContradiction;intro no
    exact yes (fun x a b e f=>Classical.byContradiction (fun ne=>no ⟨x,a,b,e,f,ne⟩))
  have xv:x≠v:=by intro t;subst x;exact ab (one _ _ xa xb)
  obtain ⟨w,vx,xw,wv⟩:∃w,F v x ∧ F x w ∧ w≠v:=by
    by_cases av:a=v
    · subst a;exact ⟨b,sf.2 _ _ xa,xb,Ne.symm ab⟩
    by_cases bv:b=v
    · subst b;exact ⟨a,sf.2 _ _ xb,xa,av⟩
    exact False.elim (ab (off x a b xv av bv xa xb))
  have xnw:x≠w:=by intro eq;exact sf.1 _ (eq ▸ xw)
  let M:Graph V:=fun i j=>F i j ∧ i∉[v,x,w] ∧ j∉[v,x,w]
  refine .inr ⟨v,x,w,Ne.symm xv,xnw,Ne.symm wv,M,
    ⟨fun i e=>sf.1 _ e.1,fun i j e=>⟨sf.2 _ _ e.1,e.2.2,e.2.1⟩⟩,?_,fun _ _ e=>e.2,?_⟩
  · intro i j k e f;exact off _ _ _ (fun z=>e.2.1 (by simp [z])) (fun z=>e.2.2 (by simp [z]))
      (fun z=>f.2.2 (by simp [z])) e.1 f.1
  · intro i j
    have incident (i j:V)(e:F i j)(m:i∈[v,x,w]):Pair v x i j ∨ Pair x w i j:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact .inl (.inl ⟨rfl,one _ _ e vx⟩)
      · by_cases jv:j=v
        · exact .inl (.inr ⟨rfl,jv⟩)
        exact .inr (.inl ⟨rfl,off _ _ _ xv jv wv e xw⟩)
      · have jv:j≠v:=by intro eq;subst j;exact xnw (one _ _ vx (sf.2 _ _ e))
        exact .inr (.inr ⟨rfl,off _ _ _ wv jv xv e (sf.2 _ _ xw)⟩)
    constructor
    · intro e
      by_cases mi:i∈[v,x,w]
      · exact .inr (incident _ _ e mi)
      by_cases mj:j∈[v,x,w]
      · have q:=incident _ _ (sf.2 _ _ e) mj;unfold Pair at q ⊢;grind
      exact .inl ⟨e,mi,mj⟩
    · rintro (m|p|p)
      · exact m.1
      · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact vx;exact sf.2 _ _ vx
      · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact xw;exact sf.2 _ _ xw

theorem leafOfMotif (v:V){F:Graph V}(s:MatchingPlusPath F):LeafAndMatching F:=by
  rcases s with m|⟨a,b,c,ab,bc,ac,M,_,m,dis,edges⟩
  · exact ⟨v,m v,fun x i j _ _ _=>m x i j⟩
  refine ⟨a,?_,?_⟩
  · intro i j e f;have p:=(edges _ _).mp e;have q:=(edges _ _).mp f
    have d:∀k,¬M a k:=fun k mk=>(dis _ _ mk).1 (by simp)
    unfold Pair at p q;grind
  · intro x i j xa ia ja e f
    have p:=(edges _ _).mp e;have q:=(edges _ _).mp f
    have n (x i:V)(e:M x i): x≠b ∧ x≠c:=by have t:=(dis _ _ e).1;simp at t;grind
    unfold Pair at p q
    rcases p with p|p|p <;> rcases q with q|q|q
    · exact m _ _ _ p q
    all_goals first | have:=n _ _ p;grind | have:=n _ _ q;grind | grind
#print axioms motifOfLeaf
#print axioms leafOfMotif
end A5.Quad
