import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9R24:Entry:=([510,252,248,240,224,192,128,0,512],0,720)
def ordinary9R24P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R24Ok:Ord (graphOf 10 ordinary9R24) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R24.1) (by decide) (by decide) ordinary9R24P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R24Weight:ordinary9R24.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R24)).length:=
  orbitWeightLower 10 ordinary9R24 [0,8,9,1,2,3,4,5,6,7] (by decide) (by decide) (by decide +kernel)
def ordinary9R25:Entry:=([1022,252,248,240,224,192,128,0,512],0,360)
def ordinary9R25P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R25Ok:Ord (graphOf 10 ordinary9R25) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R25.1) (by decide) (by decide) ordinary9R25P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R25Weight:ordinary9R25.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R25)).length:=
  orbitWeightLower 10 ordinary9R25 [0,8,9,1,2,3,4,5,6,7] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary9R25Ok
#print axioms ordinary9R25Weight
end A5.FiniteCheck
