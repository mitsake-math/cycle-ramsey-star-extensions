import A5MatchingSecondWitness
namespace A5.Equality
open Quad (AtMostOne)
set_option grind.warning false
set_option linter.unusedSectionVars false
variable {V W:Type} [DecidableEq V] [DecidableEq W] {F:Graph V}{D:Graph W}
theorem threeNeighbours {G:Graph V}{x a b c:V}(ab:a≠b)(ac:a≠c)(bc:b≠c)
    (f:∀t,t∈[a,b,c] → x≠t → G x t):¬AtMostOne G x:=by
  intro one;by_cases t:x=a
  · subst x;exact bc (one _ _ (f b (by simp) ab) (f c (by simp) ac))
  by_cases u:x=b
  · subst x;exact ac (one _ _ (f a (by simp) t) (f c (by simp) bc))
  exact ab (one _ _ (f a (by simp) t) (f b (by simp) u))
theorem firstRedLow (M:MatchingSlots F 3)(x:V):AtMostOne (R₁ M) x ↔ Outer₁ M x:=by
  constructor
  · intro h;apply Classical.byContradiction;intro no
    apply threeNeighbours (a:=M.right 0) (b:=M.right 1) (c:=M.right 2)
      (fun e=>by have:=M.rinj _ _ e;contradiction) (fun e=>by have:=M.rinj _ _ e;contradiction)
      (fun e=>by have:=M.rinj _ _ e;contradiction) _ h
    intro t m ne;refine ⟨ne,.inl ⟨no,?_⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl <;> exact rightInner M _ 
  · intro o y z a b;exact mateUnique M (a.2.resolve_left (fun h=>h.1 o)) (b.2.resolve_left (fun h=>h.1 o))
theorem firstBlueNoLow (M:MatchingSlots F 3)(x:V):¬AtMostOne (B₁ M) x:=by
  by_cases xo:Outer₁ M x
  · apply threeNeighbours (a:=M.right 0) (b:=M.right 1) (c:=M.right 2)
      (fun e=>by have:=M.rinj _ _ e;contradiction) (fun e=>by have:=M.rinj _ _ e;contradiction)
      (fun e=>by have:=M.rinj _ _ e;contradiction)
    exact fun _ _ ne=>⟨ne,.inl xo⟩
  have a:Outer₁ M (M.left 1):=(leftOuter M 1).mpr (by decide)
  have b:Outer₁ M (M.left 2):=(leftOuter M 2).mpr (by decide)
  intro low;have eq:=low _ _ ⟨fun e=>xo (e ▸ a),.inr (.inl a)⟩ ⟨fun e=>xo (e ▸ b),.inr (.inl b)⟩
  have:=M.linj _ _ eq;contradiction
theorem secondRedNoLow (M:MatchingSlots F 3)(x:V):¬AtMostOne (R₂ M) x:=by
  have root:¬Outer₂ M (M.left 0):=by simp [leftOut₂]
  by_cases xo:Outer₂ M x
  · intro low
    have r: R₂ M x (M.left 0):=⟨fun e=>root (e ▸ xo),.inr (.inr rfl)⟩
    rcases xo with a|a
    · subst x
      have e:=low _ _ (show R₂ M (M.left 2) (M.right 2) from ⟨M.dis _ _,.inl (mateSides₂ M ⟨2,.inl ⟨rfl,rfl⟩⟩)⟩) r
      exact M.dis 0 2 e.symm
    · subst x
      have e:=low _ _ (show R₂ M (M.right 2) (M.left 2) from ⟨Ne.symm (M.dis _ _),.inl (mateSides₂ M ⟨2,.inr ⟨rfl,rfl⟩⟩)⟩) r
      have:=M.linj _ _ e;contradiction
  · apply threeNeighbours (a:=M.left 0) (b:=M.right 0) (c:=M.right 1)
      (M.dis _ _) (M.dis _ _) (fun e=>by have:=M.rinj _ _ e;contradiction)
    intro t m ne;refine ⟨ne,.inl (iff_of_false xo ?_)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m;rcases m with rfl|rfl|rfl <;> simp [rightOut₂,leftOut₂]
theorem secondBlueLow (M:MatchingSlots F 3)(x:V):AtMostOne (B₂ M) x ↔ x=M.left 0:=by
  constructor
  · intro h;apply Classical.byContradiction;intro nz
    by_cases xo:Outer₂ M x
    · have a:¬Outer₂ M (M.right 0):=by simp [rightOut₂]
      have b:¬Outer₂ M (M.right 1):=by simp [rightOut₂]
      have e:=h _ _ (show B₂ M x (M.right 0) from ⟨fun eq=>a (eq ▸ xo),.inl ⟨.inl xo,nz,Ne.symm (M.dis _ _)⟩⟩)
        (show B₂ M x (M.right 1) from ⟨fun eq=>b (eq ▸ xo),.inl ⟨.inl xo,nz,Ne.symm (M.dis _ _)⟩⟩)
      have:=M.rinj _ _ e;contradiction
    · have a:Outer₂ M (M.left 2):=.inl rfl
      have b:Outer₂ M (M.right 2):=.inr rfl
      have z:¬Outer₂ M (M.left 0):=by simp [leftOut₂]
      have e:=h _ _ (show B₂ M x (M.left 2) from ⟨fun eq=>xo (eq ▸ a),.inl ⟨.inr a,nz,fun eq=>z (eq ▸ a)⟩⟩)
        (show B₂ M x (M.right 2) from ⟨fun eq=>xo (eq ▸ b),.inl ⟨.inr b,nz,fun eq=>z (eq ▸ b)⟩⟩)
      exact M.dis _ _ e
  · rintro rfl;intro i j a b
    exact mateUnique M (a.2.resolve_left (fun z=>z.2.1 rfl)) (b.2.resolve_left (fun z=>z.2.1 rfl))
theorem transferLow {G:Graph V}{K:Graph W}(e:Relabel V W)(s:Preserves e G K){x:V}(h:AtMostOne G x):AtMostOne K (e.f x):=by
  intro y z a b;obtain ⟨i,rfl⟩:=e.onto y;obtain ⟨j,rfl⟩:=e.onto z;exact congrArg e.f (h i j ((s _ _).mpr a) ((s _ _).mpr b))
theorem distinctModels (M:MatchingSlots F 3)(N:MatchingSlots D 3):
    ¬SameTemplate (R₁ M) (B₁ M) (R₂ N) (B₂ N) ∧ ¬SameTemplate (R₁ M) (B₁ M) (B₂ N) (R₂ N):=by
  have h (i:Fin 3)(hi:i.val≠0):AtMostOne (R₁ M) (M.left i):=(firstRedLow M _).mpr ((leftOuter M i).mpr hi)
  constructor
  · rintro ⟨e,p,_⟩;exact secondRedNoLow N _ (transferLow e p (h 1 (by decide)))
  · rintro ⟨e,p,_⟩
    have eq:=((secondBlueLow N _).mp (transferLow e p (h 1 (by decide)))).trans
      ((secondBlueLow N _).mp (transferLow e p (h 2 (by decide)))).symm
    have:=M.linj _ _ (e.inj _ _ eq);contradiction
#print axioms firstRedLow
#print axioms firstBlueNoLow
#print axioms secondRedNoLow
#print axioms secondBlueLow
#print axioms distinctModels
end A5.Equality
