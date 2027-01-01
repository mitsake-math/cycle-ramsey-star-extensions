import A5EightMinimalDegree
namespace A5.FiniteCheck
variable {V:Type}[DecidableEq V]
theorem upperTouches {F R B : Graph V} {k n : Nat} (o : Old F R B) (s : SShape R n k)
    (hk : 3 ≤ k) (hn : 2*k ≤ n) {r b : List V} (ext : Extension R B n k r b) (big:k+2≤(r++b).length):
    ∀i,Components.Active F i → i∈r++b:=by
  by_cases h : ∃ z, z ∈ s.p.u ∧ ¬ Access B s.p.x z
  · obtain ⟨z,mz,no⟩ := h
    have cr := crossOfOne o s
    obtain ⟨x,mx,_⟩ := fresh (bans := []) s.p.nx (by rw [s.p.lx]; simp; omega)
    have acc : ∀ i, i ∈ s.p.u → i ∉ [z] → Access B s.p.x i := by
      intro i mi ni
      simp at ni
      exact ⟨x,mx,(cr x mx i z mi mz ni).resolve_right (fun e => no ⟨x,mx,e⟩)⟩
    obtain ⟨_,sat⟩ := seats o s hk hn ext [z] acc
    obtain ⟨sub,zs,⟨d,md,rd,dz⟩,⟨a,ma,ba,az⟩⟩ := sat big
    simp at dz az
    have bz := (List.mem_append.mp (zs (show z ∈ [z] by simp))).resolve_left (fun rz =>
      avoid ext.2.1 rd rz (denseForbidden s.p.nu (by rw [s.p.lu]; omega) s.dense md mz dz))
    have bc := blockedCross o s mz no
    have full : s.p.x ⊆ b := by
      intro t mt
      exact (List.mem_append.mp (sub mt)).resolve_left (fun rt => ext.2.1
        (redDetour s.p.nu (by rw [s.p.lu]; omega) (by omega) s.dense mz md (Ne.symm dz)
          ((s.p.mem t).mp mt) rt rd (bc t mt).1))
    have saf := ext.2.2
    rw [←show 2*(k-1)+2 = 2*k by omega] at saf
    have none := blockedEdge s.p o.2.1 cr (by omega) (by omega) mz ma az bz ba full no saf
    intro i hi;obtain ⟨j,f⟩:=hi;apply sub;apply (s.p.mem i).mpr;intro mi
    obtain ⟨r',b'⟩ := (o.2.2.2 _ _).mp f
    by_cases mj : j ∈ s.p.u
    · exact none i j mi mj b'
    exact (bc j ((s.p.mem j).mpr mj)).2 i mi
      ((o.2.2.2 _ _).mpr ⟨o.1.2 _ _ r',o.2.1.2 _ _ b'⟩)
  have le := (seats o s hk hn ext [] (fun i hi _ =>
    Classical.byContradiction fun no => h ⟨i,hi,no⟩)).1
  simp only [List.length_nil] at le
  exact False.elim (by omega)

theorem allWildEndsMeetStar88 {V:Type}[DecidableEq V](H:Host V)(ord:H.all.length=10){F R B:Graph V}
    (safe:Safe F R B 8 8){r b:List V}(ext:Extension R B 8 4 r b)(sz:(r++b).length=6):
    ∀i,Components.Active F i→i∈r++b:=by
  have o:Old F R B:=⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1⟩
  have ord':H.all.length=CriticalSize 8 4:=ord.trans (by decide)
  rcases verifiedPartition H (by decide:3≤4) (by decide) ord' (by decide) R B safe with bal|⟨_,l|⟨_,l⟩⟩
  · have e:=bal.1;contradiction
  · obtain ⟨q⟩:=regularOfLarge o (by decide) (by decide) (Classical.choice l)
    exact upperTouches o q.toSShape (by decide) (by decide) ext (by omega)
  · have o':Old F B R:=⟨o.2.1,o.1,fun i j h=>(o.2.2.1 i j h).symm,fun i j=>(o.2.2.2 i j).trans and_comm⟩
    obtain ⟨q⟩:=regularOfLarge o' (by decide) (by decide) (Classical.choice l)
    have ex':Extension B R 8 4 b r:=⟨(List.perm_append_comm (l₁:=r) (l₂:=b)).nodup_iff.mp ext.1,ext.2.2,ext.2.1⟩
    have n:(b++r).length=6:=by simpa [Nat.add_comm] using sz
    intro i a;have m:=upperTouches o' q.toSShape (by decide) (by decide) ex' (by omega) i a
    simpa [List.mem_append,or_comm] using m
#print axioms upperTouches
#print axioms allWildEndsMeetStar88
end A5.FiniteCheck
