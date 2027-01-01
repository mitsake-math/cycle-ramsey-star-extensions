import A5SmallCirc
namespace A5
variable {V : Type} [DecidableEq V]

/-- Faudree–Lesniak–Schiermeyer for all orders N≥6, from the standard ordinary
even/even Ramsey upper bound. Small orders have independent kernel checks. -/
theorem complementCircFromEvenRamsey (ram : EvenRamseyInput V) : ComplementCircInput V := by
  intro H G sg six
  by_cases eq : H.all.length=6
  · exact ⟨4,by omega,ordinaryFourRamsey H G sg six⟩
  by_cases se : H.all.length=7
  · obtain ⟨L,le,mono⟩:=sevenCircumference H G sg (by omega);exact ⟨L,by omega,mono⟩
  let k:=H.all.length/3
  have div : H.all.length=3*k+H.all.length%3 := by dsimp [k];omega
  by_cases rem0 : H.all.length%3=0
  · have r:=ram H G sg (2*k) k (by omega) (by omega) (by omega) (by omega)
    exact ⟨2*k,by omega,r⟩
  by_cases rem2 : H.all.length%3=2
  · have r:=ram H G sg (2*(k+1)) (k+1) (by omega) (by omega) (by omega) (by omega)
    exact ⟨2*(k+1),by omega,r⟩
  have sz : H.all.length=3*k+1 := by omega
  have rk : PreviousRam H k := fun D sd => ram H D sd (2*k+2) k (by omega) (by omega) (by omega) (by omega)
  obtain ⟨L,le,h⟩:=circumferenceAtCritical H (by omega : 3≤k) sz rk G sg
  exact ⟨L,by omega,h⟩

theorem complementCircFromBrandt (br : BrandtInput V) : ComplementCircInput V :=
  complementCircFromEvenRamsey (evenRamseyFromBrandt br)
#print axioms complementCircFromEvenRamsey
#print axioms complementCircFromBrandt
end A5
