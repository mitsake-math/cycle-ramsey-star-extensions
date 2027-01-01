import A5HFSEvenHigh
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def swapPair {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(f:RimFrame G U n):RimFrame G U n where
  a:=f.b
  b:=f.a
  ne:=Ne.symm f.ne
  ab:=sg.2 _ _ f.ab
  c:=f.c
  oa:=f.ob
  ob:=f.oa
  part:=(List.Perm.swap ..).trans f.part
  large:=by rw [Nat.add_comm];exact f.large
theorem highCase {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)
    (supp:∀x y,G x y→x∈U ∧ y∈U)(f:RimFrame G U n)(ban:¬Nonempty (Cycle G (n-1)))
    (high:n-1≤degOn G f.a U+degOn G f.b U):BipartiteOn G:=by
  by_cases odd:n%2=1
  · exact False.elim (oddHighImpossible sg big odd f ban high)
  have no:¬Nonempty (Cycle G ((n-2)+1)):=by rwa [show n-2+1=n-1 by omega]
  obtain ⟨da,db⟩:=rimDegree sg f
  have h1:=holeIdentity sg f.c (by omega) no f.oa;have h2:=holeIdentity sg f.c (by omega) no f.ob
  by_cases h:holes f.c f.a=0
  · exact fullSideHigh sg big supp f ban high h
  · have hb:holes f.c f.b=0:=by omega
    apply fullSideHigh sg big supp (swapPair sg f) ban
    · change n-1≤degOn G f.b U+degOn G f.a U;omega
    · exact hb
def NarrowFiveInput (V:Type) [DecidableEq V]:=∀(G:Graph V)(U:List V),Simple G → U.Nodup →
  (∀x y,G x y→x∈U ∧ y∈U) → 15≤U.length → ¬BipartiteOn G →
  (U.length-1)*(U.length-1)+4<4*edgeCount G U → ∀ f:RimFrame G U U.length,
   ((degOn G f.a U+degOn G f.b U=U.length-2) ∨ (degOn G f.a U+degOn G f.b U=U.length-3)) →
    Nonempty (Cycle G (U.length-1))
theorem residualFour (I:NarrowFiveInput V):LemmaFiveInput V:=by
  classical
  intro G U sg nu supp big non den w
  obtain ⟨f⟩:=frameOfWitness nu rfl (by omega) w
  apply Classical.byContradiction;intro ban
  by_cases hi:U.length-1≤degOn G f.a U+degOn G f.b U
  · exact non (highCase sg big supp f ban hi)
  · exact ban (I G U sg nu supp big non den f (by have h:=f.large;omega))
#print axioms highCase
#print axioms residualFour
end A5.HFS
