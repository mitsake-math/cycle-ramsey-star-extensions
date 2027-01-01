import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9R20:Entry:=([254,252,248,240,224,192,128,0,512],0,45)
def ordinary9R20P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R20Ok:Ord (graphOf 10 ordinary9R20) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R20.1) (by decide) (by decide) ordinary9R20P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R20Weight:ordinary9R20.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R20)).length:=
  orbitWeightLower 10 ordinary9R20 [8,9,0,1,2,3,4,5,6,7] (by decide) (by decide) (by decide +kernel)
def ordinary9R21:Entry:=([510,252,248,240,224,192,128],0,720)
def ordinary9R21P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R21Ok:Ord (graphOf 10 ordinary9R21) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R21.1) (by decide) (by decide) ordinary9R21P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R21Weight:ordinary9R21.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R21)).length:=
  orbitWeightLower 10 ordinary9R21 [0,8,9,1,2,3,4,5,6,7] (by decide) (by decide) (by decide +kernel)
def ordinary9R22:Entry:=([1022,252,248,240,224,192,128],0,360)
def ordinary9R22P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R22Ok:Ord (graphOf 10 ordinary9R22) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R22.1) (by decide) (by decide) ordinary9R22P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R22Weight:ordinary9R22.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R22)).length:=
  orbitWeightLower 10 ordinary9R22 [0,8,9,1,2,3,4,5,6,7] (by decide) (by decide) (by decide +kernel)
def ordinary9R23:Entry:=([510,764,248,240,224,192,128],0,2520)
def ordinary9R23P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R23Ok:Ord (graphOf 10 ordinary9R23) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R23.1) (by decide) (by decide) ordinary9R23P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R23Weight:ordinary9R23.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R23)).length:=
  orbitWeightLower 10 ordinary9R23 [0,1,8,9,2,3,4,5,6,7] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary9R23Ok
#print axioms ordinary9R23Weight
end A5.FiniteCheck
