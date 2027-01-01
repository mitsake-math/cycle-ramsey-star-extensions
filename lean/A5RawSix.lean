import A5SixShape
namespace A5
set_option grind.warning false
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V]

theorem sixShapeFromRaw {F R B : Graph V} (l : RawLarge R 6 3) (safe : Safe F R B 6 6) :
    SixShape R B := by
  let p := l.p
  have o : Old F R B := ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩
  have cr := rawCross o l
  have blue := safe.2.2.2.2.2
  by_cases inac : ∃ z, z ∈ p.u ∧ ¬Access B p.x z
  · obtain ⟨z,mz,no⟩ := inac
    exact .inl ⟨⟨p,l.one,.inr (typeIIFromBlocked p o.2.1 cr (by decide) (by decide) blue mz no)⟩⟩
  have all (a : V) (ma : a ∈ p.u) : Access B p.x a := Classical.byContradiction (fun no => inac ⟨a,ma,no⟩)
  by_cases path : ∃ a b c, [a,b,c].Nodup ∧ [a,b,c] ⊆ p.u ∧ B a b ∧ B b c
  · obtain ⟨a,b,c,nd,su,ab,bc⟩ := path
    exact .inr (sixTripleFromPath l safe all nd su ab bc)
  have unique (a b c : V) (ma : a ∈ p.u) (mb : b ∈ p.u) (mc : c ∈ p.u) (ab : B a b) (bc : B b c) : a=c := by
    apply Classical.byContradiction
    intro ac
    have nab : a ≠ b := by rintro rfl; exact o.2.1.1 _ ab
    have nbc : b ≠ c := by rintro rfl; exact o.2.1.1 _ bc
    exact path ⟨a,b,c,by simp [nab,nbc,ac],by intro i hi; simp at hi; grind,ab,bc⟩
  have single : ∃ a b, ∀ i j, i ∈ p.u → j ∈ p.u → B i j → Pair a b i j := by
    obtain ⟨z,_,_⟩ := fresh (bans := []) p.nu (by simp [p.lu])
    by_cases ex : ∃ a b, a ∈ p.u ∧ b ∈ p.u ∧ B a b
    · obtain ⟨a,b,ma,mb,e⟩ := ex
      refine ⟨a,b,?_⟩
      intro c d mc md f
      have ab : a ≠ b := by rintro rfl; exact o.2.1.1 _ e
      have cd : c ≠ d := by rintro rfl; exact o.2.1.1 _ f
      by_cases ac : a = c
      · subst c; exact .inl ⟨rfl,(unique b a d mb ma md (o.2.1.2 _ _ e) f).symm⟩
      by_cases ad : a = d
      · subst d; exact .inr ⟨(unique b a c mb ma mc (o.2.1.2 _ _ e) (o.2.1.2 _ _ f)).symm,rfl⟩
      by_cases bc : b = c
      · subst c; exact .inr ⟨rfl,(unique a b d ma mb md e f).symm⟩
      by_cases bd : b = d
      · subst d; exact .inl ⟨(unique a b c ma mb mc e (o.2.1.2 _ _ f)).symm,rfl⟩
      have nn : [a,b,c,d].Nodup := by simp [*]
      exact False.elim (blue (accessibleFourTwo p o.2.1 cr all nn (by intro i hi; simp at hi; grind) e f))
    exact ⟨z,z,fun i j mi mj e => False.elim (ex ⟨i,j,mi,mj,e⟩)⟩
  exact .inl ⟨⟨p,l.one,.inl (typeIFromSingleInside p o safe.2.2.2.2.1 (by decide) l.one single)⟩⟩

def SixStart (F : Graph V) := ∀ R B, Safe F R B 6 6 →
  Nonempty (RawLarge R 6 3) ∨ Nonempty (RawLarge B 6 3)

theorem sixPartitionFromStart {F : Graph V} (raw : SixStart F) : SixPartition F := by
  intro R B safe
  rcases raw R B safe with l|l <;> obtain ⟨l⟩ := l
  · exact .inl (sixShapeFromRaw l safe)
  obtain ⟨r,b,c,f,nr,nb⟩ := safe
  exact .inr (sixShapeFromRaw l ⟨b,r,fun i j ne => (c i j ne).symm,fun i j => (f i j).trans and_comm,nb,nr⟩)
#print axioms sixPartitionFromStart
end A5
