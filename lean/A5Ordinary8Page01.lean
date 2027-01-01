import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary8R04:Entry:=([126,124,120,112,96],0,756)
def ordinary8R04P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R04Ok:Ord (graphOf 9 ordinary8R04) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R04.1) (by decide) (by decide) ordinary8R04P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R04Weight:ordinary8R04.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R04)).length:=
  orbitWeightLower 9 ordinary8R04 [5,6,7,8,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R05:Entry:=([126,124,120,112,96,0,0,256],0,756)
def ordinary8R05P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R05Ok:Ord (graphOf 9 ordinary8R05) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R05.1) (by decide) (by decide) ordinary8R05P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R05Weight:ordinary8R05.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R05)).length:=
  orbitWeightLower 9 ordinary8R05 [5,6,7,8,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R06:Entry:=([254,124,120,112,96],0,7560)
def ordinary8R06P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R06Ok:Ord (graphOf 9 ordinary8R06) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R06.1) (by decide) (by decide) ordinary8R06P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R06Weight:ordinary8R06.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R06)).length:=
  orbitWeightLower 9 ordinary8R06 [0,7,8,5,6,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R07:Entry:=([510,124,120,112,96],0,3780)
def ordinary8R07P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R07Ok:Ord (graphOf 9 ordinary8R07) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R07.1) (by decide) (by decide) ordinary8R07P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R07Weight:ordinary8R07.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R07)).length:=
  orbitWeightLower 9 ordinary8R07 [0,5,6,7,8,1,2,3,4] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary8R07Ok
#print axioms ordinary8R07Weight
end A5.FiniteCheck
