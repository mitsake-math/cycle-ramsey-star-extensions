import A5
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]

/-- The cyclic listing agrees with the actual successor of the given Cycle.
Unlike a bare existence equivalence, this keeps the original support and orientation. -/
def iterateStep (f : V → V) (a : V) : Nat → V
  | 0 => a
  | n+1 => f (iterateStep f a n)

omit [DecidableEq V] in
private theorem replay {G : Graph V} {n : Nat} (c : Cycle G n) {a : V} (ha : a ∈ c.s) :
    ∀ i, iterateStep c.next a i ∈ c.s := by
  intro i; induction i with
  | zero => exact ha
  | succ i ih => exact c.inside _ ih

omit [DecidableEq V] in
private theorem cancelRun {G : Graph V} {n : Nat} (c : Cycle G n) {a : V} (ha : a ∈ c.s) :
    ∀ i j, i ≤ j → iterateStep c.next a i = iterateStep c.next a j → a = iterateStep c.next a (j-i) := by
  intro i; induction i with
  | zero => intro j _ eq; simpa [iterateStep] using eq
  | succ i ih =>
    intro j le eq; cases j with
    | zero => omega
    | succ j =>
      rw [show j+1-(i+1)=j-i by omega]
      apply ih j (by omega)
      exact (c.inv _ (replay c ha i)).symm.trans ((congrArg c.prev eq).trans (c.inv _ (replay c ha j)))

private theorem firstReturn {G : Graph V} {n : Nat} (c : Cycle G n) {a : V} (ha : a ∈ c.s) :
    ∃ s, 0<s ∧ iterateStep c.next a s=a ∧ ∀ i, 0<i → i<s → iterateStep c.next a i ≠ a := by
  let f := iterateStep c.next a
  have dup : ∃ i j, i<j ∧ j<n+1 ∧ f i=f j := by
    apply Classical.byContradiction
    intro no
    have nd : ((List.range (n+1)).map f).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      simp only [List.length_map,List.length_range] at hi hj
      simp only [List.getElem_map,List.getElem_range]
      exact fun eq => no ⟨i,j,lt,hj,eq⟩
    have sz := size_le nd (w := c.s) (by intro v hv; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; exact replay c ha i)
    simp [c.len] at sz; omega
  obtain ⟨i,j,lt,_,eq⟩ := dup
  have ret := (cancelRun c ha i j (by omega) eq).symm
  let P (k : Nat) := 0<k ∧ f k = a
  have minimal (k : Nat) (mem : P k) : ∃ s, P s ∧ ∀ i, i<s → ¬P i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases less : ∃ i, i<k ∧ P i
      · obtain ⟨i,lt,ok⟩ := less; exact ih i lt ok
      exact ⟨k,mem,fun i lt ok => less ⟨i,lt,ok⟩⟩
  obtain ⟨k,⟨kp,ok⟩,first⟩ := minimal (j-i) ⟨by omega,ret⟩
  exact ⟨k,kp,ok,fun t pos lt eq => first t lt ⟨pos,eq⟩⟩

theorem cycleTrace {G : Graph V} {n : Nat} (c : Cycle G n) {a : V} (ha : a ∈ c.s) :
    let f := iterateStep c.next a
    f n = a ∧ ((List.range n).map f).Nodup ∧
      (∀ v, v ∈ c.s ↔ v ∈ (List.range n).map f) := by
  let f := iterateStep c.next a
  obtain ⟨k,pos,ret,first⟩ := firstReturn c ha
  let slots := (List.range k).map f
  have nn : slots.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [slots,List.length_map,List.length_range] at hi hj
    simp only [slots,List.getElem_map,List.getElem_range]
    intro eq
    exact first (j-i) (by omega) (by omega) (cancelRun c ha i j (by omega) eq).symm
  have sub : slots ⊆ c.s := by intro v m; obtain ⟨i,_,rfl⟩ := List.mem_map.mp m; exact replay c ha i
  have a0 : a ∈ slots := List.mem_map.mpr ⟨0,List.mem_range.mpr pos,rfl⟩
  have closed (x : V) (mx : x ∈ c.s) : x ∈ slots ↔ c.next x ∈ slots := by
    constructor
    · intro mem; obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mem
      have ik := List.mem_range.mp mi
      by_cases eq : i+1=k
      · change f (i+1) ∈ slots; rw [eq]; change iterateStep c.next a k ∈ slots; rwa [ret]
      exact List.mem_map.mpr ⟨i+1,List.mem_range.mpr (by omega),rfl⟩
    · intro mem; obtain ⟨j,mj,eq⟩ := List.mem_map.mp mem
      cases j with
      | zero =>
        have loop : c.next (f (k-1)) = a := by change f (k-1+1)=a; rwa [show k-1+1=k by omega]
        have same := (c.inv _ mx).symm.trans ((congrArg c.prev (eq.symm.trans loop.symm)).trans (c.inv _ (replay c ha (k-1))))
        exact same.symm ▸ List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),rfl⟩
      | succ j =>
        have same := (c.inv _ mx).symm.trans ((congrArg c.prev eq.symm).trans (c.inv _ (replay c ha j)))
        have lt := List.mem_range.mp mj
        exact same.symm ▸ List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  have eqv := oneCross c (fun x => x ∈ slots) a a (fun i hi => .inl (closed i hi))
  have rev : c.s ⊆ slots := fun i hi => (eqv a ha i hi).mp a0
  have lo := size_le nn sub
  have up := size_le c.nd rev
  have lk : slots.length = k := by simp [slots]
  have kn : k=n := by have := c.len; omega
  subst n
  exact ⟨ret,nn,fun _ => ⟨fun h => rev h, fun h => sub h⟩⟩
#print axioms cycleTrace
end A5
