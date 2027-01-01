import A5TwoPairResidual
namespace A5.Components
set_option grind.warning false
set_option maxHeartbeats 4000000
variable {V:Type} [DecidableEq V]
omit [DecidableEq V] in
theorem disjointThree {G:Graph V}{p q r t a b:V}(nd:[p,q,r,t,a,b].Nodup)
    (shape:∀i j,G i j ↔ Pair a b i j ∨ Pair p q i j ∨ Pair r t i j):MatchingEdges G:=by
  intro i j k e f;have h:=(shape _ _).mp e;have g:=(shape _ _).mp f
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true] at nd
  unfold Pair at h g;grind
theorem extraOnPairs(H:Host V){G:Graph V}(sg:Simple G){p q r t a b:V}(nd:[p,q,r,t].Nodup)(ab:a≠b)
    (bad1:¬Pair p q a b)(bad2:¬Pair r t a b)(rk:graphRank G H.all=3)
    (shape:∀i j,G i j ↔ Pair a b i j ∨ Pair p q i j ∨ Pair r t i j):TestA G 3 ∨ TestB G 3:=by
  classical
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true] at nd
  by_cases ea0:a=p
  · subst a
    by_cases eb0:b=p
    · subst b
      exact False.elim (ab rfl)
    by_cases eb1:b=q
    · subst b
      exact False.elim (bad1 (by simp [Pair]))
    by_cases eb2:b=r
    · subst b
      apply Or.inl;apply wedgeA (x:=r) (y:=p) (z:=t) (u:=p) (v:=q) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    by_cases eb3:b=t
    · subst b
      apply Or.inl;apply wedgeA (x:=t) (y:=p) (z:=r) (u:=p) (v:=q) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    apply Or.inl;apply wedgeA (x:=p) (y:=b) (z:=q) (u:=r) (v:=t) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  by_cases ea1:a=q
  · subst a
    by_cases eb0:b=p
    · subst b
      exact False.elim (bad1 (by simp [Pair]))
    by_cases eb1:b=q
    · subst b
      exact False.elim (ab rfl)
    by_cases eb2:b=r
    · subst b
      apply Or.inl;apply wedgeA (x:=r) (y:=q) (z:=t) (u:=q) (v:=p) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    by_cases eb3:b=t
    · subst b
      apply Or.inl;apply wedgeA (x:=t) (y:=q) (z:=r) (u:=q) (v:=p) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    apply Or.inl;apply wedgeA (x:=q) (y:=b) (z:=p) (u:=r) (v:=t) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  by_cases ea2:a=r
  · subst a
    by_cases eb0:b=p
    · subst b
      apply Or.inl;apply wedgeA (x:=r) (y:=p) (z:=t) (u:=p) (v:=q) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    by_cases eb1:b=q
    · subst b
      apply Or.inl;apply wedgeA (x:=r) (y:=q) (z:=t) (u:=q) (v:=p) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    by_cases eb2:b=r
    · subst b
      exact False.elim (ab rfl)
    by_cases eb3:b=t
    · subst b
      exact False.elim (bad2 (by simp [Pair]))
    apply Or.inl;apply wedgeA (x:=r) (y:=b) (z:=t) (u:=p) (v:=q) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  by_cases ea3:a=t
  · subst a
    by_cases eb0:b=p
    · subst b
      apply Or.inl;apply wedgeA (x:=t) (y:=p) (z:=r) (u:=p) (v:=q) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    by_cases eb1:b=q
    · subst b
      apply Or.inl;apply wedgeA (x:=t) (y:=q) (z:=r) (u:=q) (v:=p) sg
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
      · grind
      · intro i j;rw [shape] <;> unfold Pair <;> grind
    by_cases eb2:b=r
    · subst b
      exact False.elim (bad2 (by simp [Pair]))
    by_cases eb3:b=t
    · subst b
      exact False.elim (ab rfl)
    apply Or.inl;apply wedgeA (x:=t) (y:=b) (z:=r) (u:=p) (v:=q) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  by_cases eb0:b=p
  · subst b
    apply Or.inl;apply wedgeA (x:=p) (y:=a) (z:=q) (u:=r) (v:=t) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  by_cases eb1:b=q
  · subst b
    apply Or.inl;apply wedgeA (x:=q) (y:=a) (z:=p) (u:=r) (v:=t) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  by_cases eb2:b=r
  · subst b
    apply Or.inl;apply wedgeA (x:=r) (y:=a) (z:=t) (u:=p) (v:=q) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  by_cases eb3:b=t
  · subst b
    apply Or.inl;apply wedgeA (x:=t) (y:=a) (z:=r) (u:=p) (v:=q) sg
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];grind
    · grind
    · intro i j;rw [shape] <;> unfold Pair <;> grind
  have sn:[p,q,r,t,a,b].Nodup:=by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true];grind
  have mt:=disjointThree sn shape;have e:=matchingRankExact H.nd sg (fun x y _=>⟨H.full x,H.full y⟩) mt
  exact .inr (threeMatchingB H sg mt (by omega))
theorem threeAllSlots(H:Host V){G:Graph V}(sg:Simple G)(rk:graphRank G H.all=3)(has:HasBridge G):TestA G 3 ∨ TestB G 3:=by
  classical
  obtain ⟨a,b,br⟩:=has
  let D:=dropEdge G a b
  by_cases mt:MatchingEdges D
  · have minus:=bridgeRankDrop H sg br
    have m:=matchingRankExact H.nd (simpleDrop sg a b) (fun x y _=>⟨H.full x,H.full y⟩) mt
    have four:(supportKey H.all D).length=4:=by change graphRank D H.all+1=graphRank G H.all at minus;change (supportKey H.all D).length=2*graphRank D H.all at m;omega
    obtain ⟨p,q,r,t,nd,eq⟩:=matchingFourShape H (simpleDrop sg a b) mt four
    have no:¬D a b:=fun h=>h.2 (.inl ⟨rfl,rfl⟩)
    have ev:=removeAdd sg br.1
    apply extraOnPairs H sg nd (a:=a) (b:=b) (fun e=>sg.1 _ (e ▸ br.1)) (fun p=>no ((eq _ _).mpr (.inl p))) (fun r=>no ((eq _ _).mpr (.inr r))) rk
    intro i j;have same:Pair a b i j ∨ D i j ↔ G i j:=Iff.of_eq (congrFun (congrFun ev i) j)
    exact same.symm.trans (or_congr Iff.rfl (eq _ _))
  · exact .inl (smallResidualA H sg br rk mt)
#print axioms threeAllSlots
end A5.Components
