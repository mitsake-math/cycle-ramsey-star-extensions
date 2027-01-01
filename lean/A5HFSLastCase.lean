import A5HFSGapCharge
namespace A5.HFS
variable {V:Type} [DecidableEq V]
def EvenFiveInput (V:Type) [DecidableEq V]:=∀(G:Graph V)(U:List V),Simple G → U.Nodup →
  (∀x y,G x y→x∈U ∧ y∈U) → 15≤U.length → ¬BipartiteOn G →
  (U.length-1)*(U.length-1)+4<4*edgeCount G U → ∀ f:RimFrame G U U.length,
   IsMaximum f → degOn G f.b U≤degOn G f.a U → U.length%2=0 → exteriorSum f=U.length-2 →
    Nonempty (Cycle G (U.length-1))
theorem residualOne (I:EvenFiveInput V):LemmaFiveInput V:=by
  apply residualThree;intro G U sg nu supp big non den f mx ord cases
  rcases cases with ⟨even,middle⟩|low
  · exact I G U sg nu supp big non den f mx ord even middle
  · exact lowBoth sg big f mx low den
#print axioms residualOne
end A5.HFS
