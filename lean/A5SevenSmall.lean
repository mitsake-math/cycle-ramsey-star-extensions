import A5Exchange
import A5EightCert
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1700000
variable {V : Type} [DecidableEq V]
private theorem finSeven (i : Fin 7) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
private theorem finThree (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

/-- If no red seven-cycle has a triple outside, every vertex outside
this one has at most one red neighbour on it. -/
theorem k4SmallRaw (H : Host V) {F R B : Graph V} (order : H.all.length=CriticalSize 8 4)
    (s : Safe F R B 8 8) (c : Cycle R 7) (no9 : ¬Nonempty (Cycle R 9))
    (small : ∀ h : Cycle R 7, ¬ExternalTriple h) : Nonempty (RawLarge R 8 4) := by
  obtain ⟨out,ndout,lenout,outiff⟩ := outside H c.nd
  have sz : H.all.length=10 := order
  have oldsz := c.len
  let split : Split V 7 3 := ⟨c.s,out,c.len,by omega,c.nd,ndout,outiff⟩
  refine ⟨⟨split,?_⟩⟩
  intro x mx a b ma mb xa xb
  change x∈out at mx
  change a∈c.s at ma
  change b∈c.s at mb
  apply Classical.byContradiction; intro ab
  obtain ⟨aux,injaux,good⟩ := freshSlots out [x] ndout 2 (by simp; omega)
  let outer (i : Fin 3) := if i=0 then x else if i=1 then aux 0 else aux 1
  have om (i : Fin 3) : outer i∉c.s := by
    apply (outiff _).mp
    rcases finThree i with rfl|rfl|rfl <;> first | exact mx | exact (good 0).1 | exact (good 1).1
  have x0 : x ≠ aux 0 := fun eq => (good 0).2 (by simp [eq])
  have x1 : x ≠ aux 1 := fun eq => (good 1).2 (by simp [eq])
  have sep : aux 0 ≠ aux 1 := fun eq => (by decide : (0:Fin 2)≠1) (injaux _ _ eq)
  have oi (i j : Fin 3) : outer i=outer j → i=j := by
    rcases finThree i with rfl|rfl|rfl <;> rcases finThree j with rfl|rfl|rfl <;>
      simp [outer,x0,x1,sep,Ne.symm x0,Ne.symm x1,Ne.symm sep]
  let old (i : Fin 7) := iterateStep c.next a i.val
  have mem (i : Fin 7) : old i∈c.s := traceInside c ma i.val
  obtain ⟨ret,nn,enum⟩ := cycleTrace c ma
  have inj (i j : Fin 7) : old i=old j → i=j := fun eq => Fin.ext (injectionRange nn i.isLt j.isLt eq)
  have next (i : Fin 7) : old (Eight.step 1 i)=c.next (old i) := by
    rcases finSeven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact ret.symm
  have next2 (i : Fin 7) : old (Eight.step 2 i)=c.next (c.next (old i)) := by
    have eq : Eight.step 2 i=Eight.step 1 (Eight.step 1 i) := by
      rcases finSeven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [eq,next,next]
  have prev (i : Fin 7) : old (Eight.step 6 i)=c.prev (old i) := by
    have eq : Eight.step 1 (Eight.step 6 i)=i := by
      rcases finSeven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h := c.inv _ (mem (Eight.step 6 i))
    rw [←next,eq] at h; exact h.symm
  let p : Eight.P := fun x i => R (outer x) (old i)
  let q : Eight.Q := fun i j => B (old i) (old j)
  have sym (i j : Fin 7) : Eight.und q i j ↔ B (old i) (old j) := by
    unfold Eight.und; split
    · exact Iff.rfl
    exact ⟨s.2.1.2 _ _,s.2.1.2 _ _⟩
  let v : Eight.T → V := Sum.elim outer old
  have vi (i j : Eight.T) : v i=v j → i=j := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact fun e => congrArg Sum.inl (oi _ _ e)
      | inr j => intro e; change outer i=old j at e; exact False.elim (om i (e.symm ▸ mem j))
    | inr i =>
      cases j with
      | inl j => intro e; change old i=outer j at e; exact False.elim (om j (e ▸ mem i))
      | inr j => exact fun e => congrArg Sum.inr (inj _ _ e)
  have edge (i j : Eight.T) : Eight.edge p q i j → B (v i) (v j) := by
    cases i with
    | inl o =>
      cases j with
      | inl y => exact False.elim
      | inr j => exact (s.2.2.1 (outer o) (old j) (fun h => om o (h.symm ▸ mem j))).resolve_left
    | inr i =>
      cases j with
      | inl y => exact fun n => s.2.1.2 _ _ ((s.2.2.1 (outer y) (old i) (fun h => om y (h.symm ▸ mem i))).resolve_left n)
      | inr j => exact (sym _ _).mp
  apply Eight.impossible (p:=p) (q:=q)
  constructor
  · exact xa
  · obtain ⟨i,mi,eq⟩ := List.mem_map.mp ((enum b).mp mb)
    let j : Fin 7 := ⟨i,List.mem_range.mp mi⟩
    have eq' : old j=b := eq
    have n : j≠0 := fun e => ab (by rw [← eq',e]; rfl)
    have fact : p 0 j := by change R x (old j); rwa [eq']
    rcases finSeven j with u|u|u|u|u|u|u
    · exact False.elim (n u)
    · exact .inl (u ▸ fact)
    · exact .inr (.inl (u ▸ fact))
    · exact .inr (.inr (.inl (u ▸ fact)))
    · exact .inr (.inr (.inr (.inl (u ▸ fact))))
    · exact .inr (.inr (.inr (.inr (.inl (u ▸ fact)))))
    · exact .inr (.inr (.inr (.inr (.inr ((u ▸ fact))))))
  · intro o i j d nd h1 h2 h3
    have ni := (mapDistinct inj nd)
    simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ni
    exact small c ⟨outer o,old i,old j,old d,om o,mem i,mem j,mem d,ni.1.1,ni.1.2,ni.2.1,h1,h2,h3⟩
  · intro o i h1 h2
    apply noConsecutiveExternal s.1 c (by decide) s.2.2.2.2.1 (om o) (mem i) h1
    change R (outer o) (c.next (old i)); rwa [←next]
  · intro o i j t goodt ne h1 h2
    apply (sym _ _).mpr
    have z := shiftsPure s.1 s.2.2.1 c (by decide) s.2.2.2.2.1 no9 (om o) (mem i) (mem j) (fun e => ne (inj _ _ e)) h1 h2
    rcases goodt with rfl|rfl
    · rw [next,next]; exact z.1.1
    rw [prev,prev]; exact z.2.1
  · intro o i t a1 a2 a3 h1 h2
    apply (sym _ _).mpr
    rw [next]
    apply exchangeMiddleBlue s.1 s.2.2.1 c (by decide) small (mem i) (om o) h1 _ (mem t)
    · exact fun e => a1 (inj _ _ e)
    · rw [←next]; exact fun e => a2 (inj _ _ e)
    · rw [←next2]; exact fun e => a3 (inj _ _ e)
    change R (outer o) (c.next (c.next (old i))); rwa [←next2]
  intro i j k l m n o z nd a1 a2 a3 a4 a5 a6 a7 a8
  exact s.2.2.2.2.2 (closeChain (mapDistinct vi nd) rfl (by decide : 3≤8)
    ⟨edge _ _ a1,edge _ _ a2,edge _ _ a3,edge _ _ a4,edge _ _ a5,edge _ _ a6,edge _ _ a7,edge _ _ a8⟩)
#print axioms k4SmallRaw
end A5
