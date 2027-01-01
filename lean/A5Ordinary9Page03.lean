import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9R12:Entry:=([510,252,248,240,224,192,0,0,512],0,15120)
def ordinary9R12P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R12Ok:Ord (graphOf 10 ordinary9R12) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R12.1) (by decide) (by decide) ordinary9R12P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R12Weight:ordinary9R12.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R12)).length:=
  orbitWeightLower 10 ordinary9R12 [0,8,9,6,7,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R13:Entry:=([1022,252,248,240,224,192,0,0,512],0,7560)
def ordinary9R13P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R13Ok:Ord (graphOf 10 ordinary9R13) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R13.1) (by decide) (by decide) ordinary9R13P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R13Weight:ordinary9R13.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R13)).length:=
  orbitWeightLower 10 ordinary9R13 [0,6,7,8,9,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R14:Entry:=([254,252,248,240,224,192,256],0,5040)
def ordinary9R14P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R14Ok:Ord (graphOf 10 ordinary9R14) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R14.1) (by decide) (by decide) ordinary9R14P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R14Weight:ordinary9R14.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R14)).length:=
  orbitWeightLower 10 ordinary9R14 [6,7,8,9,0,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R15:Entry:=([254,252,248,240,224,192,768],0,2520)
def ordinary9R15P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R15Ok:Ord (graphOf 10 ordinary9R15) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R15.1) (by decide) (by decide) ordinary9R15P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R15Weight:ordinary9R15.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R15)).length:=
  orbitWeightLower 10 ordinary9R15 [6,7,8,9,0,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary9R15Ok
#print axioms ordinary9R15Weight
end A5.FiniteCheck
