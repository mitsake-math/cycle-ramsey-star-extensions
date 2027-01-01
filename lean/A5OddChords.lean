import A5Unequal
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1300000
variable {V : Type} [DecidableEq V]

theorem forcedChord {R B : Graph V} (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L d : Nat} (c : Cycle R L) (pos : 1≤d) (lt : d<L) (big : 3≤L-d+1)
    (ban : ¬Nonempty (Cycle R (L-d+1))) {a : V} (ma : a∈c.s) :
    B a (iterateStep c.next a d) := by
  obtain ⟨_,nn,_⟩ := cycleTrace c ma
  have diff : a≠iterateStep c.next a d := by
    intro e; have := injectionRange nn (i:=0) (j:=d) (by omega) lt e; omega
  apply (cover _ _ diff).resolve_left
  intro edge
  have shorter := replaceArc c ma pos lt [] (by simp) (by simp) edge (by simpa using big)
  exact ban (by simpa using shorter)

omit [DecidableEq V] in
theorem arcRange {G : Graph V} (f : Nat→V) (i j : Nat)
    (edges : ∀ s, i≤s → s<i+j+1 → G (f s) (f (s+1))) :
    Chain G (f i) ((List.range' (i+1) j).map f) (f (i+j+1)) := by
  induction j generalizing i with
  | zero => exact edges i (by omega) (by omega)
  | succ j ih =>
    rw [List.range'_succ,List.map_cons]
    refine ⟨edges i (by omega) (by omega),?_⟩
    have h := ih (i+1) (fun s lo hi => edges s (by omega) (by omega))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem fromRun {G : Graph V} {L : Nat} (f : Nat→V) (big : 3≤L) (ret : f L=f 0)
    (inj : ∀ i j, i<L → j<L → f i=f j → i=j) (edges : ∀ i, i<L → G (f i) (f (i+1))) :
    Nonempty (Cycle G L) := by
  let w := (List.range' 1 (L-1)).map f
  have nd : ((0 :: List.range' 1 (L-1)).map f).Nodup := by
    have base : (0 :: List.range' 1 (L-1)).Nodup := List.nodup_cons.mpr
      ⟨fun m => by have := List.mem_range'_1.mp m; omega,List.nodup_range' ..⟩
    have bound (i : Nat) (m : i∈0::List.range' 1 (L-1)) : i<L := by
      rcases List.mem_cons.mp m with rfl|m; omega
      have := List.mem_range'_1.mp m; omega
    exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun mi mj ne eq => ne (inj _ _ (bound _ mi) (bound _ mj) eq)) base)
  have h := arcRange f 0 (L-1) (fun i _ hi => edges i (by omega))
  rw [show 0+(L-1)+1=L by omega,ret] at h
  exact closeChain (a:=f 0) (l:=w) nd (by simp [w]; omega) big h

def OnSet (G : Graph V) (U : List V) : Graph V := fun a b => a∈U ∧ b∈U ∧ G a b

omit [DecidableEq V] in
theorem weakenCycle {G D : Graph V} {L : Nat} (c : Cycle G L) (sub : ∀ a b, G a b → D a b) :
    Nonempty (Cycle D L) := ⟨⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,fun i mi => sub _ _ (c.edge i mi),c.cut⟩⟩

omit [DecidableEq V] in
theorem ownSupport {G : Graph V} {L : Nat} (c : Cycle G L) : Nonempty (Cycle (OnSet G c.s) L) :=
  ⟨⟨c.s,c.nd,c.len,c.next,c.prev,c.inside,c.inv,c.diff,
    fun i mi => ⟨mi,c.inside i mi,c.edge i mi⟩,c.cut⟩⟩

/-- An odd red cycle with all distance-two chords blue gives an odd
blue Hamilton cycle on the very same vertex set, not just somewhere in V. -/
theorem oddBlueOnSameSet {R B : Graph V} (cover : ∀ i j, i≠j → R i j ∨ B i j)
    {L : Nat} (c : Cycle R L) (big : 5≤L) (odd : L%2=1)
    (ban : ¬Nonempty (Cycle R (L-1))) : Nonempty (Cycle (OnSet B c.s) L) := by
  obtain ⟨a,ma,_⟩ := fresh (bans:=[]) c.nd (by simp [c.len]; omega)
  let f := iterateStep c.next a
  obtain ⟨ret,nn,_⟩ := cycleTrace c ma
  have ret : f L=f 0 := ret
  have period (t : Nat) : f (L+t)=f t := by
    induction t with
    | zero => simpa using ret
    | succ t ih => exact congrArg c.next ih
  let g (i : Nat) := f (2*i)
  have ret' : g L=g 0 := by change f (2*L)=f 0; rw [show 2*L=L+L by omega,period,ret]
  have repr (i : Nat) (hi : i<L) : g i=f (if 2*i<L then 2*i else 2*i-L) := by
    by_cases h : 2*i<L
    · simp [g,h]
    simp only [g,if_neg h]
    calc f (2*i)=f (L+(2*i-L)) := congrArg f (by omega)
         _=_ := period _
  have inj (i j : Nat) (hi : i<L) (hj : j<L) (e : g i=g j) : i=j := by
    rw [repr i hi,repr j hj] at e
    have bnd (v : Nat) (hv : v<L) : (if 2*v<L then 2*v else 2*v-L)<L := by split <;> omega
    have same := injectionRange nn (bnd i hi) (bnd j hj) e
    split at same <;> split at same <;> omega
  apply fromRun g (by omega) ret' inj
  intro i _
  have e := forcedChord cover c (d:=2) (by decide) (by omega) (by omega)
    (by rw [show L-2+1=L-1 by omega]; exact ban) (traceInside c ma (2*i))
  have idx : 2*(i+1)=2*i+2 := by omega
  exact ⟨traceInside c ma _,traceInside c ma _,by change B (f (2*i)) (f (2*(i+1))); rw [idx]; exact e⟩
#print axioms oddBlueOnSameSet
end A5

