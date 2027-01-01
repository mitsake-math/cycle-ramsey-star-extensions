import A5Interior
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1000000
variable {V : Type} [DecidableEq V]

/-- The partition assertion of Appendix A, without assuming I, II, or III. -/
structure RawLarge (R : Graph V) (n k : Nat) where
  p : Split V (n-1) (k-1)
  one : ∀ x, x ∈ p.x → ∀ i j, i ∈ p.u → j ∈ p.u → R x i → R x j → i = j

omit [DecidableEq V] in
theorem rawCross {R B F : Graph V} {n k : Nat} (o : Old F R B) (l : RawLarge R n k) :
    Cross B l.p.u l.p.x := by
  intro x mx i j mi mj ne
  have red (a : V) (ma : a ∈ l.p.u) (h : ¬B x a) :=
    (o.2.2.1 x a (by rintro rfl; exact (l.p.mem _).mp mx ma)).resolve_right h
  exact Classical.or_iff_not_imp_left.mpr (fun ni => Classical.byContradiction
    (fun nj => ne (l.one x mx i j mi mj (red i mi ni) (red j mj nj))))

theorem singleInterior {B : Graph V} {q m : Nat} (p : Split V q m)
    (sg : Simple B) (cr : Cross B p.u p.x) (hm : 2 ≤ m) (room : m+4 ≤ q)
    (all : ∀ a, a ∈ p.u → Access B p.x a) (safe : ¬Nonempty (Cycle B (2*m+2))) :
    ∃ c d, ∀ i j, i ∈ p.u → j ∈ p.u → B i j → Pair c d i j := by
  have unique := accessibleMatching p sg cr hm room all safe
  obtain ⟨z,_,_⟩ := fresh (bans := []) p.nu (by rw [p.lu]; simp; omega)
  by_cases ex : ∃ a b, a ∈ p.u ∧ b ∈ p.u ∧ B a b
  · obtain ⟨a,b,ma,mb,e⟩ := ex
    refine ⟨a,b,?_⟩
    intro c d mc md f
    have ab : a ≠ b := by rintro rfl; exact sg.1 _ e
    have cd : c ≠ d := by rintro rfl; exact sg.1 _ f
    by_cases ac : a = c
    · subst c; exact .inl ⟨rfl,(unique b a d mb ma md (sg.2 _ _ e) f).symm⟩
    by_cases ad : a = d
    · subst d; exact .inr ⟨(unique b a c mb ma mc (sg.2 _ _ e) (sg.2 _ _ f)).symm,rfl⟩
    by_cases bc : b = c
    · subst c; exact .inr ⟨rfl,(unique a b d ma mb md e f).symm⟩
    by_cases bd : b = d
    · subst d; exact .inl ⟨(unique a b c ma mb mc e (sg.2 _ _ f)).symm,rfl⟩
    have nn : [a,b,c,d].Nodup := by simp [*]
    have su : [a,b,c,d] ⊆ p.u := by intro i hi; simp at hi; grind
    by_cases two : m=2
    · subst m; exact False.elim (safe (accessibleFourTwo p sg cr all nn su e f))
    exact False.elim (safe (accessibleFourMany p sg cr (by omega) room all nn su e f))
  exact ⟨z,z,fun i j mi mj e => False.elim (ex ⟨i,j,mi,mj,e⟩)⟩

theorem largeFromRaw {R B F : Graph V} {n k : Nat} (hk : 3 ≤ k) (hn : 2*k ≤ n)
    (big : 7 ≤ n) (l : RawLarge R n k) (safe : Safe F R B n (2*k)) : Nonempty (Large R B n k) := by
  have o : Old F R B := ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩
  have r := safe.2.2.2.2.1
  have b := safe.2.2.2.2.2
  have cr := rawCross o l
  have room : k-1+4 ≤ n-1 := by omega
  have b' : ¬Nonempty (Cycle B (2*(k-1)+2)) := by rwa [show 2*(k-1)+2 = 2*k by omega]
  by_cases inac : ∃ z, z ∈ l.p.u ∧ ¬Access B l.p.x z
  · obtain ⟨z,mz,no⟩ := inac
    exact ⟨⟨l.p,l.one,.inr (typeIIFromBlocked l.p o.2.1 cr (by omega) (by omega) b' mz no)⟩⟩
  have all (a : V) (ma : a ∈ l.p.u) : Access B l.p.x a :=
    Classical.byContradiction (fun no => inac ⟨a,ma,no⟩)
  have s := singleInterior l.p o.2.1 cr (by omega) room all b'
  have r' : ¬Nonempty (Cycle R (n-1+1)) := by rwa [show n-1+1=n by omega]
  exact ⟨⟨l.p,l.one,.inl (typeIFromSingleInside l.p o r' (by omega) l.one s)⟩⟩

def PartitionStart (F : Graph V) (n k : Nat) :=
  ∀ R B, Safe F R B n (2*k) →
    (n%2 = 1 ∧ n ≤ 3*k ∧ Nonempty (TShape R B k)) ∨
    ((n%2 = 0 ∨ 3*k ≤ n) ∧
      (Nonempty (RawLarge R n k) ∨ (n = 2*k ∧ Nonempty (RawLarge B n k))))

theorem partitionFromStart {F : Graph V} {n k : Nat}
    (hk : 3 ≤ k) (hn : 2*k ≤ n) (big : 7 ≤ n) (raw : PartitionStart F n k) :
    PartitionTheorem F n k := by
  intro R B safe
  rcases raw R B safe with t|⟨range,rest⟩
  · exact .inl t
  refine .inr ⟨range,?_⟩
  rcases rest with l|⟨eq,l⟩
  · obtain ⟨l⟩ := l
    exact .inl (largeFromRaw hk hn big l safe)
  obtain ⟨l⟩ := l
  have rev : Safe F B R n (2*k) := by
    obtain ⟨r,b,c,f,nr,nb⟩ := safe
    rw [eq] at nr ⊢
    exact ⟨b,r,fun i j ne => (c i j ne).symm,fun i j => (f i j).trans and_comm,nb,nr⟩
  exact .inr ⟨eq,largeFromRaw hk hn big l rev⟩
#print axioms singleInterior
#print axioms partitionFromStart
end A5
