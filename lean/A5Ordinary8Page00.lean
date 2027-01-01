import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary8R00:Entry:=([126,124,120,432,64,64],0,15120)
def ordinary8R00P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R00Ok:Ord (graphOf 9 ordinary8R00) 8 6:=by
  exact chartII (n:=8) (k:=3) (literalSimple 9 ordinary8R00.1) (by decide) (by decide) ordinary8R00P 3 6 4 5 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary8R00Weight:ordinary8R00.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R00)).length:=
  orbitWeightLower 9 ordinary8R00 [3,6,4,5,7,8,0,1,2] (by decide) (by decide) (by decide +kernel)
def ordinary8R01:Entry:=([126,124,120,432,64,64,0,256],0,15120)
def ordinary8R01P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R01Ok:Ord (graphOf 9 ordinary8R01) 8 6:=by
  exact chartII (n:=8) (k:=3) (literalSimple 9 ordinary8R01.1) (by decide) (by decide) ordinary8R01P 3 6 4 5 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary8R01Weight:ordinary8R01.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R01)).length:=
  orbitWeightLower 9 ordinary8R01 [3,6,4,5,7,8,0,1,2] (by decide) (by decide) (by decide +kernel)
def ordinary8R02:Entry:=([126,124,120,112,416],0,7560)
def ordinary8R02P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R02Ok:Ord (graphOf 9 ordinary8R02) 8 6:=by
  exact chartII (n:=8) (k:=3) (literalSimple 9 ordinary8R02.1) (by decide) (by decide) ordinary8R02P 4 6 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary8R02Weight:ordinary8R02.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R02)).length:=
  orbitWeightLower 9 ordinary8R02 [4,5,6,7,8,0,1,2,3] (by decide) (by decide) (by decide +kernel)
def ordinary8R03:Entry:=([126,124,120,112,416,0,0,256],0,7560)
def ordinary8R03P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R03Ok:Ord (graphOf 9 ordinary8R03) 8 6:=by
  exact chartII (n:=8) (k:=3) (literalSimple 9 ordinary8R03.1) (by decide) (by decide) ordinary8R03P 4 6 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary8R03Weight:ordinary8R03.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R03)).length:=
  orbitWeightLower 9 ordinary8R03 [4,5,6,7,8,0,1,2,3] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary8R03Ok
#print axioms ordinary8R03Weight
end A5.FiniteCheck
