import A5MatchingNormal
namespace A5.Equality
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V W:Type} [DecidableEq V] [DecidableEq W]{F:Graph V}{D:Graph W}{k:Nat}
theorem firstIsomorphic (H:Host V)(H':Host W)(sz:H.all.length=H'.all.length)(M:MatchingSlots F k)(N:MatchingSlots D k):
    SameTemplate (R₁ M) (B₁ M) (R₁ N) (B₁ N):=by
  obtain ⟨c⟩:=renameSlots H H' M N sz
  have eq (x y:V):c.f x=c.f y ↔ x=y:=⟨c.inj _ _,congrArg c.f⟩
  have o(x:V):Outer₁ N (c.f x) ↔ Outer₁ M x:=by
    unfold Outer₁;apply exists_congr;intro i;rw [←c.left i,eq]
  have pair(x y:V):Pair₀ N (c.f x) (c.f y) ↔ Pair₀ M x y:=by
    unfold Pair₀;apply exists_congr;intro i;rw [←c.left i,←c.right i];rw [←preservePair c.toRelabel]
  refine ⟨c.toRelabel,?_,?_⟩
  · intro x y;change R₁ M x y ↔ R₁ N (c.f x) (c.f y);simp [R₁,o,Ne,eq,←preserveMate c]
  · intro x y;change B₁ M x y ↔ B₁ N (c.f x) (c.f y);simp [B₁,o,pair,Ne,eq]
theorem secondIsomorphic (H:Host V)(H':Host W)(sz:H.all.length=H'.all.length)(M:MatchingSlots F 3)(N:MatchingSlots D 3):
    SameTemplate (R₂ M) (B₂ M) (R₂ N) (B₂ N):=by
  obtain ⟨c⟩:=renameSlots H H' M N sz
  have eq (x y:V):c.f x=c.f y ↔ x=y:=⟨c.inj _ _,congrArg c.f⟩
  have o(x:V):Outer₂ N (c.f x) ↔ Outer₂ M x:=by simp only [Outer₂,endpoint,←c.left,←c.right,eq]
  refine ⟨c.toRelabel,?_,?_⟩
  · intro x y;change R₂ M x y ↔ R₂ N (c.f x) (c.f y);simp only [R₂,o,←c.left,Ne,eq]
  · intro x y;change B₂ M x y ↔ B₂ N (c.f x) (c.f y);simp only [B₂,o,←c.left,Ne,eq,←preserveMate c]
theorem notSingle (M:MatchingSlots F k)(hk:2≤k):¬Single F:=by
  rintro ⟨a,b,h⟩
  let i:Fin k:=⟨0,by omega⟩;let j:Fin k:=⟨1,by omega⟩
  have hit (t:Fin k):endpoint M t a:=(h _ _ (M.edge t)).elim (fun p=>.inl p.1.symm) (fun p=>.inr p.2.symm)
  have e:=congrArg Fin.val (idxUnique M (hit i) (hit j));contradiction
def FirstModel (F R B:Graph V)(k:Nat):Prop:=∃M:MatchingSlots F k,R=R₁ M ∧ B=B₁ M
def SecondModel(F R B:Graph V):Prop:=∃M:MatchingSlots F 3,R=R₂ M ∧ B=B₂ M
def Models (F R B:Graph V)(k:Nat):Prop:=FirstModel F R B k ∨ (k=3 ∧ SecondModel F R B)

theorem ofLarge {F R B:Graph V}(o:Old F R B){n k:Nat}(hk:3≤k)(M:MatchingSlots F k)(l:Large R B n k):Models F R B k:=by
  rcases l.kind with first|second
  · exact .inl (normalizeOne l.p (by omega) M o l.one first)
  obtain ⟨_,_,_,_,_,_,_,_,eq⟩:=secondSizes l.p hk M o l.one second
  subst k;exact .inr ⟨rfl,normalizeTwo l.p M o l.one second⟩

theorem classification (H:Host V){F R B:Graph V}{n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (order:H.all.length=CriticalSize n k)(M:MatchingSlots F k)(sf:Safe F R B n (2*k)):
    Models F R B k ∨ (n=2*k ∧ Models F B R k):=by
  have o: Old F R B:=⟨sf.1,sf.2.1,sf.2.2.1,sf.2.2.2.1⟩
  have rev: Old F B R:=⟨o.2.1,o.1,fun i j ne=>(o.2.2.1 i j ne).symm,fun i j=>(o.2.2.2 i j).trans and_comm⟩
  by_cases large:7≤n
  · rcases verifiedPartition H hk hn order large R B sf with bal|⟨_,ls|⟨eq,ls⟩⟩
    · exact False.elim ((notSingle M (by omega)) (tSingle o (Classical.choice bal.2.2)))
    · exact .inl (ofLarge o hk M (Classical.choice ls))
    · exact .inr ⟨eq,ofLarge rev hk M (Classical.choice ls)⟩
  have n6:n=6:=by omega
  have k3:k=3:=by omega
  subst n;subst k
  have small:=sixPartitionFromStart (sevenRawPartition H order F) R B sf
  rcases small with a|a
  · rcases a with l|t
    · exact .inl (ofLarge o hk M (Classical.choice l))
    · exact False.elim (noTriple M o (Classical.choice t))
  · rcases a with l|t
    · exact .inr ⟨rfl,ofLarge rev hk M (Classical.choice l)⟩
    · exact False.elim (noTriple M rev (Classical.choice t))
#print axioms firstIsomorphic
#print axioms secondIsomorphic
#print axioms classification
end A5.Equality
