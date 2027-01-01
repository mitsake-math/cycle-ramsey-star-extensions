import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary8R20:Entry:=([510,124,120,112,96,64],0,252)
def ordinary8R20P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R20Ok:Ord (graphOf 9 ordinary8R20) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R20.1) (by decide) (by decide) ordinary8R20P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R20Weight:ordinary8R20.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R20)).length:=
  orbitWeightLower 9 ordinary8R20 [0,7,8,1,2,3,4,5,6] (by decide) (by decide) (by decide +kernel)
def ordinary8R21:Entry:=([254,380,120,112,96,64],0,1512)
def ordinary8R21P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R21Ok:Ord (graphOf 9 ordinary8R21) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R21.1) (by decide) (by decide) ordinary8R21P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R21Weight:ordinary8R21.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R21)).length:=
  orbitWeightLower 9 ordinary8R21 [0,1,7,8,2,3,4,5,6] (by decide) (by decide) (by decide +kernel)
def ordinary8R22:Entry:=([254,124,120,112,96,64,0,256],0,504)
def ordinary8R22P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R22Ok:Ord (graphOf 9 ordinary8R22) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R22.1) (by decide) (by decide) ordinary8R22P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R22Weight:ordinary8R22.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R22)).length:=
  orbitWeightLower 9 ordinary8R22 [0,7,8,1,2,3,4,5,6] (by decide) (by decide) (by decide +kernel)
def ordinary8R23:Entry:=([510,124,120,112,96,64,0,256],0,252)
def ordinary8R23P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R23Ok:Ord (graphOf 9 ordinary8R23) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R23.1) (by decide) (by decide) ordinary8R23P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R23Weight:ordinary8R23.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R23)).length:=
  orbitWeightLower 9 ordinary8R23 [0,7,8,1,2,3,4,5,6] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary8R23Ok
#print axioms ordinary8R23Weight
end A5.FiniteCheck
