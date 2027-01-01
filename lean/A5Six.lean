import A5
import A5SixCert
namespace A5
namespace SixCert
variable {W : Type} [DecidableEq W]
private theorem adSym {V : Type} {G : Graph V} {l : List V} (g : Simple G) :
    ∀ i j, adjoin G l i j → adjoin G l j i := by
  intro i j e
  cases i <;> cases j <;> first | exact e | exact g.2 _ _ e

private theorem embeddedCycle {G : Graph W} (u : I → W)
    (inj : ∀ i j, u i = u j → i = j) {a b c d e f : I}
    (nd : [a,b,c,d,e,f].Nodup)
    (fa : G (u f) (u a)) (ab : G (u a) (u b)) (bc : G (u b) (u c))
    (cd : G (u c) (u d)) (de : G (u d) (u e)) (ef : G (u e) (u f)) :
    Nonempty (Cycle G 6) := by
  have m : ([a,b,c,d,e,f].map u).Nodup := List.pairwise_map.mpr
    (nd.imp (fun ne eq => ne (inj _ _ eq)))
  exact closeChain (a := u a) (l := [u b,u c,u d,u e,u f])
    m rfl (by decide) ⟨ab,bc,cd,de,ef,fa⟩

omit [DecidableEq W] in
private theorem eIff {G : Graph W} (sym : ∀ x y, G x y → G y x) (u : I → W) (i j : I) :
    E (fun a b => G (u a) (u b)) i j ↔ G (u i) (u j) := by
  unfold E
  split
  · exact Iff.rfl
  · exact ⟨sym _ _,sym _ _⟩

private theorem extraction {R B : Graph W} (u : I → W)
    (inj : ∀ i j, u i = u j → i = j) (sr : ∀ x y, R x y → R y x)
    (cover : ∀ i j, i ≠ j → Allowed i j → R (u i) (u j) ∨ B (u i) (u j))
    (hr : ¬ Nonempty (Cycle R 6)) (hb : ¬ Nonempty (Cycle B 6)) :
    NoHex (fun a b => R (u a) (u b)) := by
  intro a b c d e f ⟨nd,a₀,a₁,a₂,a₃,a₄,a₅⟩
  have edge := eIff sr u
  constructor
  · intro fa ab bc cd de ef
    exact hr (embeddedCycle u inj nd ((edge _ _).mp fa) ((edge _ _).mp ab)
      ((edge _ _).mp bc) ((edge _ _).mp cd) ((edge _ _).mp de) ((edge _ _).mp ef))
  · intro fa ab bc cd de ef
    have blue (x y) (ne : x ≠ y) (al : Allowed x y) (h : ¬ E (fun a b => R (u a) (u b)) x y) :=
      (cover x y ne al).resolve_left (fun t => h ((edge _ _).mpr t))
    have ds := nd
    simp [List.nodup_cons] at ds
    exact hb (embeddedCycle u inj nd (blue _ _ (by intro he; subst_vars; simp_all) a₀ fa)
      (blue _ _ (by intro he; subst_vars; simp_all) a₁ ab) (blue _ _ (by intro he; subst_vars; simp_all) a₂ bc)
      (blue _ _ (by intro he; subst_vars; simp_all) a₃ cd) (blue _ _ (by intro he; subst_vars; simp_all) a₄ de) (blue _ _ (by intro he; subst_vars; simp_all) a₅ ef))

variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
private theorem orderInj {s : List V} (nd : s.Nodup) {i j : Nat} (hi : i < s.length) (hj : j < s.length)
    (eq : s[i] = s[j]) : i = j := by
  have pw := List.pairwise_iff_getElem.mp nd
  by_cases lt : i < j
  · exact False.elim (pw i j hi hj lt eq)
  by_cases gt : j < i
  · exact False.elim (pw j i hj hi gt eq.symm)
  omega

theorem sixReduction (H : Host V) (order : H.all.length = 7) (contr : ∀ {p}, NoHex p → False) :
    OrdinarySix V := by
  intro d att
  apply Classical.byContradiction
  intro bad
  obtain ⟨R,B,r,b,sr,_,co,_,nd,len,hr,hb⟩ := att
  let l := (r ++ b).take 6
  have L : l.length = 6 := by simp [l,List.length_take,len]; omega
  have nl : l.Nodup := (List.take_sublist ..).nodup nd
  obtain ⟨z,_,freshZ⟩ := fresh (bans := l) H.nd (by omega)
  let s := l ++ [z]
  have S : s.length = 7 := by simp [s,L]
  have ns : s.Nodup := List.pairwise_append.mpr ⟨nl,by simp,by
    intro i hi j hj; simp at hj; subst j; intro e; exact freshZ (e ▸ hi)⟩
  let u (i : I) : Option V := if h : i.val < 7 then some (s[i.val]'(by omega)) else none
  have inj : ∀ i j, u i = u j → i = j := by
    intro i j eq
    apply Fin.ext
    by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
    · simp only [u,dif_pos hi,dif_pos hj,Option.some.injEq] at eq
      exact orderInj ns (by omega) (by omega) eq
    · simp [u,hi,hj] at eq
    · simp [u,hi,hj] at eq
    · have := i.isLt; have := j.isLt; omega
  have near (i : I) (hi : i.val < 6) : s[i.val]'(by omega) ∈ r ++ b := by
    have ix : i.val < l.length := by omega
    simpa only [s,List.getElem_append_left ix] using
      (List.mem_of_mem_take (List.getElem_mem ix) : l[i.val] ∈ r ++ b)
  have cov (i j : I) (ne : i ≠ j) (al : Allowed i j) :
      adjoin R r (u i) (u j) ∨ adjoin B b (u i) (u j) := by
    have ni : i.val ≠ j.val := fun e => ne (Fin.ext e)
    have ii := i.isLt
    have jj := j.isLt
    have miss : ¬ (i.val = 6 ∧ j.val = 7) ∧ ¬ (i.val = 7 ∧ j.val = 6) := by
      constructor
      · rintro ⟨h,g⟩; exact al (.inl ⟨Fin.ext h,Fin.ext g⟩)
      · rintro ⟨h,g⟩; exact al (.inr ⟨Fin.ext h,Fin.ext g⟩)
    by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
    · simp only [u,dif_pos hi,dif_pos hj,adjoin]
      exact co _ _ (fun eq => ni (orderInj ns (by omega) (by omega) eq))
    · simp only [u,dif_pos hi,dif_neg hj,adjoin]
      exact List.mem_append.mp (near i (by omega))
    · simp only [u,dif_neg hi,dif_pos hj,adjoin]
      exact List.mem_append.mp (near j (by omega))
    · omega
  exact contr (extraction u inj (adSym sr) cov hr hb)
theorem ordinarySixProved (H : Host V) (order : H.all.length = 7) : OrdinarySix V :=
  sixReduction H order (fun {p} h => impossible (p := p) h)
#print axioms ordinarySixProved
end SixCert
end A5
