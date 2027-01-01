import A5MatchingLowDegrees
namespace A5.Equality
set_option linter.unusedSectionVars false
variable {V W:Type} [DecidableEq V] [DecidableEq W]
def AllowedIso (n k:Nat)(R B:Graph V)(S T:Graph W):Prop:=
  SameTemplate R B S T ∨ (n=2*k ∧ SameTemplate R B T S)
theorem swapBoth {R B:Graph V}{S T:Graph W}(h:SameTemplate R B S T):SameTemplate B R T S:=by
  obtain ⟨e,p,q⟩:=h;exact ⟨e,q,p⟩
theorem sizeForS {k n:Nat}(range:n%2=0 ∨ 3*k≤n):CriticalSize n k=n-1+(k-1):=by
  unfold CriticalSize;split
  · rw [Nat.max_eq_left];omega
  · rfl

/-- One exhibited representative plus an equivalence to it for every safe template.
The extra colour exchange in AllowedIso is permitted only on the diagonal. -/
theorem exactlyOne (H:Host V){F:Graph V}{n k:Nat}(hk:4≤k)(hn:2*k≤n)(range:n%2=0 ∨ 3*k≤n)
    (order:H.all.length=CriticalSize n k)(M:MatchingSlots F k)(pure:∀x y,F x y ↔ mate M x y):
    Safe F (R₁ M) (B₁ M) n (2*k) ∧
      ∀R B,Safe F R B n (2*k) → AllowedIso n k R B (R₁ M) (B₁ M):=by
  refine ⟨firstExists H M pure (by omega) hn (order.trans (sizeForS range)),?_⟩
  intro R B safe
  rcases classification H (by omega) hn order M safe with f|⟨eq,f⟩
  · rcases f with ⟨N,r,b⟩|⟨kk,_⟩
    · subst R;subst B;exact .inl (firstIsomorphic H H rfl N M)
    · omega
  · rcases f with ⟨N,b,r⟩|⟨kk,_⟩
    · subst R;subst B;exact .inr ⟨eq,swapBoth (firstIsomorphic H H rfl N M)⟩
    · omega

/-- Two exhibited safe representatives, inequivalent even with unrestricted colour
exchange; every admissible labelled template is equivalent to one of them. -/
theorem exactlyTwo (H:Host V){F:Graph V}{n:Nat}(hn:6≤n)(range:n%2=0 ∨ 9≤n)
    (order:H.all.length=CriticalSize n 3)(M:MatchingSlots F 3)(pure:∀x y,F x y ↔ mate M x y):
    Safe F (R₁ M) (B₁ M) n 6 ∧ Safe F (R₂ M) (B₂ M) n 6 ∧
    ¬SameTemplate (R₁ M) (B₁ M) (R₂ M) (B₂ M) ∧ ¬SameTemplate (R₁ M) (B₁ M) (B₂ M) (R₂ M) ∧
      ∀R B,Safe F R B n 6 → AllowedIso n 3 R B (R₁ M) (B₁ M) ∨ AllowedIso n 3 R B (R₂ M) (B₂ M):=by
  have sz:H.all.length=n-1+2:=order.trans (sizeForS range)
  refine ⟨firstExists H M pure (by decide) hn sz,secondExists H M pure hn sz,(distinctModels M M).1,(distinctModels M M).2,?_⟩
  intro R B safe
  rcases classification H (by decide) hn order M safe with f|⟨eq,f⟩
  · rcases f with ⟨N,r,b⟩|⟨_,N,r,b⟩
    · subst R;subst B;exact .inl (.inl (firstIsomorphic H H rfl N M))
    · subst R;subst B;exact .inr (.inl (secondIsomorphic H H rfl N M))
  · rcases f with ⟨N,b,r⟩|⟨_,N,b,r⟩
    · subst R;subst B;exact .inl (.inr ⟨eq,swapBoth (firstIsomorphic H H rfl N M)⟩)
    · subst R;subst B;exact .inr (.inr ⟨eq,swapBoth (secondIsomorphic H H rfl N M)⟩)
#print axioms exactlyOne
#print axioms exactlyTwo
end A5.Equality
