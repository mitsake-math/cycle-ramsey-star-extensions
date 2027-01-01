import A5HFSMiddleOdd
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def ThreeFiveInput (V:Type) [DecidableEq V]:=∀(G:Graph V)(U:List V),Simple G → U.Nodup →
  (∀x y,G x y→x∈U ∧ y∈U) → 15≤U.length → ¬BipartiteOn G →
  (U.length-1)*(U.length-1)+4<4*edgeCount G U → ∀ f:RimFrame G U U.length,
   IsMaximum f → degOn G f.b U≤degOn G f.a U →
   ((U.length%2=0 ∧ exteriorSum f=U.length-2) ∨ exteriorSum f=U.length-3) →
    Nonempty (Cycle G (U.length-1))
theorem residualThree (I:ThreeFiveInput V):LemmaFiveInput V:=by
  classical
  intro G U sg nu supp big non den w
  obtain ⟨f⟩:=frameOfWitness nu rfl (by omega) w
  obtain ⟨z,mz⟩:=chooseMaximum f
  have orient:∃g:RimFrame G U U.length,IsMaximum g ∧ degOn G g.b U≤degOn G g.a U:=by
    by_cases ord:degOn G z.b U≤degOn G z.a U
    · exact ⟨z,mz,ord⟩
    · refine ⟨swapPair sg z,?_,?_⟩
      · intro g;have alt:exteriorSum (swapPair sg z)=exteriorSum z:=Nat.add_comm ..;rw [alt];exact mz g
      · change degOn G z.a U≤degOn G z.b U;omega
  obtain ⟨g,mx,ord⟩:=orient
  apply Classical.byContradiction;intro ban
  by_cases hi:U.length-1≤exteriorSum g
  · exact non (highCase sg big supp g ban hi)
  have lo:=g.large;change U.length-3≤exteriorSum g at lo
  by_cases mid:exteriorSum g=U.length-2
  · by_cases odd:U.length%2=1
    · exact ban (middleOdd sg big odd g mx mid ord den)
    · exact ban (I G U sg nu supp big non den g mx ord (.inl ⟨by omega,mid⟩))
  · exact ban (I G U sg nu supp big non den g mx ord (.inr (by omega)))
#print axioms residualThree
end A5.HFS
