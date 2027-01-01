import A5K5
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V]
omit [DecidableEq V] in
def forgetOn {R : Graph V} {u : List V} {L : Nat} (c : Cycle (OnSet R u) L) : Cycle R L :=
  ⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,fun i mi => (c.edge i mi).2.2,c.cut⟩

theorem fullBySize {u v : List V} (nu : u.Nodup) (nv : v.Nodup) (sub : u⊆v) (len : u.length=v.length) :
    ∀ t, t∈v → t∈u := by
  intro t mt
  apply Classical.byContradiction; intro out
  have h := size_le nu (w:=v.erase t) (by intro i mi; exact nv.mem_erase_iff.mpr ⟨fun e => out (e ▸ mi),sub mi⟩)
  have eq := List.length_erase_of_mem mt; have pos := List.length_pos_of_mem mt; omega

/-- Replace the middle vertex of a two-edge arc by an exterior red
vertex, preserving the entire remaining support of the cycle. -/
theorem swapMiddle {R : Graph V} (sr : Simple R) {L : Nat} (c : Cycle R L) (big : 4≤L)
    {a x : V} (ma : a∈c.s) (ox : x∉c.s) (xa : R x a) (xb : R x (c.next (c.next a))) :
    ∃ h : Cycle R L, ∀ i, i∈h.s ↔ i=x ∨ (i∈c.s ∧ i≠c.next a) := by
  let f := iterateStep c.next a
  let g (i : Nat) := if i=1 then x else f i
  obtain ⟨ret,nn,_⟩ := cycleTrace c ma
  have ret : f L=a := ret
  have inj := @injectionRange V f L nn
  have nd (i : Nat) (li : i<L) (one : i≠1) : f i≠c.next a := fun e => one (inj li (by omega) e)
  let U := x::c.s.erase (c.next a)
  have ux : x∈U := List.mem_cons_self ..
  have ok (i : Nat) (l : i<L) : g i∈U := by
    unfold g; split; exact ux
    rename_i one
    exact List.mem_cons_of_mem _ (c.nd.mem_erase_iff.mpr ⟨nd i l one,traceInside c ma i⟩)
  have rend : g L=g 0 := by simp [g,show L≠1 by omega,ret,f,iterateStep]
  have e (i : Nat) (li : i<L) : R (g i) (g (i+1)) := by
    by_cases z : i=0
    · subst i; exact sr.2 _ _ xa
    by_cases o : i=1
    · subst i; exact xb
    simp only [g,if_neg o,if_neg (show i+1≠1 by omega)]
    exact c.edge _ (traceInside c ma i)
  obtain ⟨h⟩ := fromRun (G:=OnSet R U) g (by omega) rend (by
    intro i j li lj eq
    by_cases oi : i=1 <;> by_cases oj : j=1
    · omega
    · simp [g,oi,oj] at eq; exact False.elim (ox (eq ▸ traceInside c ma j))
    · simp [g,oi,oj] at eq; exact False.elim (ox (eq ▸ traceInside c ma i))
    simp [g,oi,oj] at eq; exact inj li lj eq) (by
    intro i li
    have m : g (i+1)∈U := by
      by_cases last : i+1=L
      · rw [last,rend]; exact ok 0 (by omega)
      exact ok _ (by omega)
    exact ⟨ok i li,m,e i li⟩)
  have ulen : U.length=L := by
    have old := c.inside a ma; have sz := List.length_erase_of_mem old; simp [U,sz,c.len]; omega
  have un : U.Nodup := List.nodup_cons.mpr ⟨fun m => ox (List.mem_of_mem_erase m),c.nd.erase _⟩
  have sub : h.s⊆U := fun i mi => (h.edge i mi).1
  have equal := fullBySize h.nd un sub (h.len.trans ulen.symm)
  refine ⟨forgetOn h,?_⟩
  intro i
  change i∈h.s ↔ _
  have iff : i∈h.s ↔ i∈U := ⟨fun m => sub m, equal i⟩
  rw [iff]; simp [U,c.nd.mem_erase_iff,and_comm]

/-- If every red L-cycle has no exterior triple, the removed middle vertex
must be pure blue to every other old point apart from the two endpoints. -/
theorem exchangeMiddleBlue {R B : Graph V} (sr : Simple R) (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (big : 4≤L) (all : ∀ h : Cycle R L, ¬ExternalTriple h)
    {a x d : V} (ma : a∈c.s) (ox : x∉c.s) (xa : R x a) (xb : R x (c.next (c.next a)))
    (md : d∈c.s) (da : d≠a) (dm : d≠c.next a) (db : d≠c.next (c.next a)) :
    B (c.next a) d := by
  obtain ⟨h,mem⟩ := swapMiddle sr c big ma ox xa xb
  have mm := c.inside a ma; have mb := c.inside _ mm
  have am := c.edge a ma; have mb' := c.edge _ mm
  have amn : a≠c.next a := fun e => sr.1 _ (by simpa only [← e] using am)
  have mbn : c.next a≠c.next (c.next a) := fun e => sr.1 _ (by simpa only [← e] using mb')
  obtain ⟨_,nn,_⟩ := cycleTrace c ma
  have ab : a≠c.next (c.next a) := by intro e; have := injectionRange nn (i:=0) (j:=2) (by omega) (by omega) e; omega
  apply (cover _ _ (Ne.symm dm)).resolve_left
  intro trouble
  apply all h
  refine ⟨c.next a,a,c.next (c.next a),d,?_,(mem a).mpr (.inr ⟨ma,amn⟩),
    (mem _).mpr (.inr ⟨mb,Ne.symm mbn⟩),(mem _).mpr (.inr ⟨md,dm⟩),ab,Ne.symm da,Ne.symm db,sr.2 _ _ am,mb',trouble⟩
  intro hit
  rcases (mem _).mp hit with eq|⟨_,ne⟩
  · exact ox (eq ▸ mm)
  exact ne rfl
#print axioms swapMiddle
#print axioms exchangeMiddleBlue
end A5
