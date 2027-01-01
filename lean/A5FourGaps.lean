import A5UnequalThree
namespace A5
variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
theorem atMostTwo {P : V→Prop} (d : V) (ban : ∀ a b c, P a → P b → P c → a≠b → a≠c → b≠c → False) :
    ∃ a b, ∀ i, P i → i=a ∨ i=b := by
  by_cases ex : ∃ a b, P a ∧ P b ∧ a≠b
  · obtain ⟨a,b,ma,mb,ab⟩ := ex
    refine ⟨a,b,?_⟩
    intro i mi
    by_cases ia : i=a; exact .inl ia
    exact .inr (Classical.byContradiction (fun ib => ban a b i ma mb mi ab (Ne.symm ia) (Ne.symm ib)))
  obtain ⟨a,all⟩ := pick (P:=P) d (fun i j mi mj ne => ex ⟨i,j,mi,mj,ne⟩)
  exact ⟨a,a,fun i mi => .inl (all i mi)⟩

theorem fourGapsUnequal {R B : Graph V} (sr : Simple R) (sb : Simple B) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (no1 : ¬Nonempty (Cycle R (L+1))) (no2 : ¬Nonempty (Cycle R (L+2)))
    {X : List V} (nx : X.Nodup) (off : ∀ i, i∈X → i∉c.s)
    (hm : 2≤X.length) (room : 2*X.length+3≤L) (safe : ¬Nonempty (Cycle B (2*X.length+2))) :
    Gaps B c.s X 4 := by
  have few (x : V) (mx : x∈X) : ∃ a b, ∀ i, i∈c.s ∧ R x i → i=a ∨ i=b := by
    apply atMostTwo x
    intro a b d pa pb pd ab ad bd
    exact noThreeUnequal sr sb cover c no1 no2 nx off hm room safe mx pa.1 pb.1 pd.1 ab ad bd pa.2 pb.2 pd.2
  intro x y mx my _
  obtain ⟨a,b,one⟩ := few x mx; obtain ⟨c1,d,two⟩ := few y my
  refine ⟨[a,b,c1,d],by simp,?_⟩
  intro i mi ni
  simp only [List.mem_cons,List.not_mem_nil,not_or] at ni
  have nox : ¬R x i := fun e => (one i ⟨mi,e⟩).elim ni.1 ni.2.1
  have noy : ¬R y i := fun e => (two i ⟨mi,e⟩).elim ni.2.2.1 ni.2.2.2.1
  exact ⟨(cover x i (fun e => off x mx (e ▸ mi))).resolve_left nox,
    sb.2 _ _ ((cover y i (fun e => off y my (e ▸ mi))).resolve_left noy)⟩
#print axioms fourGapsUnequal
end A5

