import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary8R12:Entry:=([126,124,120,112,96,128],0,3024)
def ordinary8R12P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R12Ok:Ord (graphOf 9 ordinary8R12) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R12.1) (by decide) (by decide) ordinary8R12P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R12Weight:ordinary8R12.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R12)).length:=
  orbitWeightLower 9 ordinary8R12 [5,6,7,8,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R13:Entry:=([126,124,120,112,96,384],0,1512)
def ordinary8R13P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R13Ok:Ord (graphOf 9 ordinary8R13) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R13.1) (by decide) (by decide) ordinary8R13P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R13Weight:ordinary8R13.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R13)).length:=
  orbitWeightLower 9 ordinary8R13 [5,6,7,8,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R14:Entry:=([126,124,120,112,96,128,256],0,1512)
def ordinary8R14P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R14Ok:Ord (graphOf 9 ordinary8R14) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R14.1) (by decide) (by decide) ordinary8R14P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R14Weight:ordinary8R14.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R14)).length:=
  orbitWeightLower 9 ordinary8R14 [5,6,7,8,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R15:Entry:=([126,124,120,112,96,128,0,256],0,3024)
def ordinary8R15P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R15Ok:Ord (graphOf 9 ordinary8R15) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R15.1) (by decide) (by decide) ordinary8R15P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨5,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R15Weight:ordinary8R15.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R15)).length:=
  orbitWeightLower 9 ordinary8R15 [5,6,7,8,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary8R15Ok
#print axioms ordinary8R15Weight
end A5.FiniteCheck
