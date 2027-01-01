import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary8R08:Entry:=([254,380,120,112,96],0,15120)
def ordinary8R08P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R08Ok:Ord (graphOf 9 ordinary8R08) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R08.1) (by decide) (by decide) ordinary8R08P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R08Weight:ordinary8R08.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R08)).length:=
  orbitWeightLower 9 ordinary8R08 [0,1,7,8,5,6,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R09:Entry:=([254,124,120,112,96,256],0,15120)
def ordinary8R09P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R09Ok:Ord (graphOf 9 ordinary8R09) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R09.1) (by decide) (by decide) ordinary8R09P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R09Weight:ordinary8R09.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R09)).length:=
  orbitWeightLower 9 ordinary8R09 [0,5,6,7,8,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R10:Entry:=([254,124,120,112,96,0,0,256],0,7560)
def ordinary8R10P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R10Ok:Ord (graphOf 9 ordinary8R10) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R10.1) (by decide) (by decide) ordinary8R10P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R10Weight:ordinary8R10.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R10)).length:=
  orbitWeightLower 9 ordinary8R10 [0,7,8,5,6,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R11:Entry:=([510,124,120,112,96,0,0,256],0,3780)
def ordinary8R11P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R11Ok:Ord (graphOf 9 ordinary8R11) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R11.1) (by decide) (by decide) ordinary8R11P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R11Weight:ordinary8R11.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R11)).length:=
  orbitWeightLower 9 ordinary8R11 [0,5,6,7,8,1,2,3,4] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary8R11Ok
#print axioms ordinary8R11Weight
end A5.FiniteCheck
