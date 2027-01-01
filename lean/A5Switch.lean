import A5Trace
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem arcChain {G : Graph V} (f : Nat → V) (edges : ∀ i, G (f i) (f (i+1)))
    (s t : Nat) : Chain G (f s) ((List.range' (s+1) t).map f) (f (s+t+1)) := by
  induction t generalizing s with
  | zero => exact edges s
  | succ t ih =>
    rw [List.range'_succ,List.map_cons]
    exact ⟨edges s,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (s+1)⟩

omit [DecidableEq V] in
theorem traceInside {G : Graph V} {n : Nat} (c : Cycle G n) {a : V} (ha : a ∈ c.s) (s : Nat) :
    iterateStep c.next a s ∈ c.s := by
  induction s with
  | zero => exact ha
  | succ s ih => exact c.inside _ ih

omit [DecidableEq V] in
theorem injectionRange {f : Nat → V} {n : Nat} (nd : ((List.range n).map f).Nodup) {i j : Nat}
    (hi : i<n) (hj : j<n) (eq : f i = f j) : i=j := by
  have sep (a b : Nat) (ha : a<n) (hb : b<n) (ab : a<b) : f a ≠ f b := by
    have h := List.pairwise_iff_getElem.mp nd a b (by simp [ha]) (by simp [hb]) ab
    simpa using h
  by_cases ij : i<j
  · exact False.elim (sep _ _ hi hj ij eq)
  by_cases ji : j<i
  · exact False.elim (sep _ _ hj hi ji eq.symm)
  omega

/-- Replace the first d old edges by a fresh simple detour. It yields the
exact new length, even if the old cycle list was not given in cyclic order. -/
theorem replaceArc {G : Graph V} {n : Nat} (c : Cycle G n) {a : V} (ha : a ∈ c.s)
    {d : Nat} (pos : 1 ≤ d) (lt : d<n) (extra : List V) (nd : extra.Nodup)
    (off : ∀ v, v ∈ extra → v ∉ c.s)
    (detour : Chain G a extra (iterateStep c.next a d))
    (big : 3 ≤ n-d+1+extra.length) : Nonempty (Cycle G (n-d+1+extra.length)) := by
  let f := iterateStep c.next a
  obtain ⟨ret,nn,_⟩ := cycleTrace c ha
  have inj := @injectionRange V f n nn
  let idx := List.range' (d+1) (n-d-1)
  let tail := idx.map f
  have ib (i : Nat) (hi : i ∈ idx) : d<i ∧ i<n := by
    have u := List.mem_range'_1.mp hi; omega
  have sn : (f d::tail).Nodup := by
    have ndIdx : (d::idx).Nodup := List.nodup_cons.mpr ⟨fun h => by have := (ib _ h).1; omega,List.nodup_range' ..⟩
    change ((d::idx).map f).Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ndIdx
    intro i j mi mj ne eq
    have bound : ∀ v, v ∈ d::idx → v<n := by intro v h; rcases List.mem_cons.mp h with rfl|h; exact lt; exact (ib v h).2
    exact ne (inj (bound i mi) (bound j mj) eq)
  have old (v : V) (mv : v ∈ f d::tail) : v ∈ c.s := by
    rcases List.mem_cons.mp mv with rfl|mv
    · exact traceInside c ha d
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mv; exact traceInside c ha i
  have no0 : a ∉ f d::tail := by
    intro m; rcases List.mem_cons.mp m with m|m
    · have := inj (i := 0) (j := d) (by omega) lt m; omega
    obtain ⟨i,mi,eq⟩ := List.mem_map.mp m
    have := inj (i := i) (j := 0) (ib _ mi).2 (by omega) eq
    have := (ib _ mi).1; omega
  have final : (a::(extra ++ f d::tail)).Nodup := List.nodup_cons.mpr ⟨by
    rw [List.mem_append]; exact fun h => h.elim (fun m => off a m ha) no0,
    List.pairwise_append.mpr ⟨nd,sn,fun i mi j mj eq => off i mi (eq ▸ old j mj)⟩⟩
  have edges (i : Nat) : G (f i) (f (i+1)) := c.edge _ (traceInside c ha i)
  have endpath := arcChain f edges d (n-d-1)
  have ret2 : f n = a := ret
  rw [show d+(n-d-1)+1=n by omega,ret2] at endpath
  exact closeChain final (by simp [tail,idx]; omega) big (chainAdd detour endpath)

/-- Two successive old neighbours of the same outside vertex would insert it. -/
theorem noConsecutiveExternal {G : Graph V} (sg : Simple G) {n : Nat} (c : Cycle G n)
    (len : 3 ≤ n) (no : ¬Nonempty (Cycle G (n+1))) {x a : V}
    (off : x ∉ c.s) (ha : a ∈ c.s) (xa : G x a) : ¬G x (c.next a) := by
  intro xb
  have z := replaceArc c ha (d := 1) (by decide) (by omega) [x] (by simp)
    (by intro v mv; simp at mv; exact mv ▸ off) (show Chain G a [x] (c.next a) from ⟨sg.2 _ _ xa,xb⟩)
    (by simp <;> omega)
  apply no
  rwa [show n-1+1+[x].length=n+1 by simp <;> omega] at z

/-- External vertices that see old vertices one or two steps apart cannot
be joined in the cycle colour, if neither of the next two lengths occurs. -/
theorem noExternalJoin {G : Graph V} (sg : Simple G) {n : Nat} (c : Cycle G n)
    (len : 3 ≤ n) (no1 : ¬Nonempty (Cycle G (n+1))) (no2 : ¬Nonempty (Cycle G (n+2)))
    {a x y : V} (ha : a ∈ c.s) (hx : x ∉ c.s) (hy : y ∉ c.s) (xa : G x a) {d : Nat}
    (dist : d=1 ∨ d=2) (yb : G y (iterateStep c.next a d)) : ¬ G x y := by
  intro xy
  have ne : x ≠ y := by rintro rfl; exact sg.1 _ xy
  have z := replaceArc c ha (d := d) (by omega) (by omega) [x,y] (by simp [ne])
    (by intro v mv; simp at mv; grind) (show Chain G a [x,y] (iterateStep c.next a d) from ⟨sg.2 _ _ xa,xy,yb⟩)
    (by simp <;> omega)
  rcases dist with rfl|rfl
  · apply no2; rwa [show n-1+1+[x,y].length=n+2 by simp <;> omega] at z
  · apply no1; rwa [show n-2+1+[x,y].length=n+1 by simp <;> omega] at z
#print axioms replaceArc
#print axioms noConsecutiveExternal
#print axioms noExternalJoin
end A5
