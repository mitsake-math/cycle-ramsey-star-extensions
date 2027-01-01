import A5BrandtLow
namespace A5
set_option grind.warning false
variable {V : Type}
theorem spliceAfter {G : Graph V} {a b x y v : V} {l : List V}
    (ch : Chain G a l b) (mv : v∈a::l) (vy : G v y) (yx : G y x)
    (follow : ∀u,u∈l++[b] → G v u → G x u) :
    ∃w,Chain G a w b ∧ w.Perm (y::x::l) := by
  induction l generalizing a with
  | nil =>
    have z : v=a := by simpa using mv
    subst a;exact ⟨[y,x],⟨vy,yx,follow b (by simp) ch⟩,.refl _⟩
  | cons t l ih =>
    rcases List.mem_cons.mp mv with rfl|inRest
    · exact ⟨y::x::t::l,⟨vy,yx,follow t (by simp) ch.1,ch.2⟩,.refl _⟩
    · obtain ⟨w,h,p⟩:=ih ch.2 inRest (fun u m=>follow u (by simpa using List.mem_cons_of_mem t m))
      exact ⟨t::w,⟨ch.1,h⟩,(p.cons t).trans ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons y))⟩

theorem spansInsertAfter {G : Graph V} {a b x y v : V} {U : List V} (path : Spans G U a b)
    (mv : v∈U) (ne : v≠b) (xo : x∉U) (yo : y∉U) (xy:x≠y) (vy : G v y) (yx : G y x)
    (follow : ∀u,u∈U → G v u → G x u) : Spans G (y::x::U) a b := by
  obtain ⟨l,h,n,cover⟩:=path
  have m : v∈a::l := by
    rcases List.mem_cons.mp ((cover v).mpr mv) with z|z
    · exact List.mem_cons.mpr (.inl z)
    rcases List.mem_cons.mp z with z|z
    · contradiction
    · exact List.mem_cons_of_mem _ z
  obtain ⟨w,ch,perm⟩:=spliceAfter h m vy yx (fun u mu=>follow u ((cover u).mp (by
    rcases List.mem_append.mp mu with mu|mu
    · simp [mu]
    · simp at mu;subst u;simp)))
  have px (i : V) : i∈w ↔ i=y ∨ i=x ∨ i∈l := by simp only [←List.mem_cons];exact perm.mem_iff
  have outsideX : x∉a::b::l:=fun m=>xo ((cover _).mp m)
  have outsideY : y∉a::b::l:=fun m=>yo ((cover _).mp m)
  simp only [List.mem_cons,not_or] at outsideX outsideY
  have ndw : w.Nodup := perm.symm.nodup (by simp only [List.nodup_cons,List.mem_cons,not_or];exact ⟨⟨Ne.symm xy,outsideY.2.2⟩,outsideX.2.2,(List.nodup_cons.mp (List.nodup_cons.mp n).2).2⟩)
  refine ⟨w,ch,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,not_or] at n ⊢
    refine ⟨⟨n.1.1,?_⟩,?_,ndw⟩
    · intro m;rcases (px _).mp m with q|q|q;exact outsideY.1 q.symm;exact outsideX.1 q.symm;exact n.1.2 q
    · intro m;rcases (px _).mp m with q|q|q;exact outsideY.2.1 q.symm;exact outsideX.2.1 q.symm;exact n.2.1 q
  · intro i;rw [List.mem_cons,List.mem_cons,px, List.mem_cons,List.mem_cons,←cover]
    simp only [List.mem_cons];grind

#print axioms spansInsertAfter
end A5

