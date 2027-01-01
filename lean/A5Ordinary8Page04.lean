import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary8R16:Entry:=([126,124,120,112,96,384,0,256],0,1512)
def ordinary8R16P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R16Ok:Ord (graphOf 9 ordinary8R16) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R16.1) (by decide) (by decide) ordinary8R16P 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨5,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R16Weight:ordinary8R16.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R16)).length:=
  orbitWeightLower 9 ordinary8R16 [5,6,7,8,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary8R17:Entry:=([126,124,120,112,96,64],0,36)
def ordinary8R17P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R17Ok:Ord (graphOf 9 ordinary8R17) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R17.1) (by decide) (by decide) ordinary8R17P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R17Weight:ordinary8R17.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R17)).length:=
  orbitWeightLower 9 ordinary8R17 [7,8,0,1,2,3,4,5,6] (by decide) (by decide) (by decide +kernel)
def ordinary8R18:Entry:=([126,124,120,112,96,64,0,256],0,36)
def ordinary8R18P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R18Ok:Ord (graphOf 9 ordinary8R18) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R18.1) (by decide) (by decide) ordinary8R18P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary8R18Weight:ordinary8R18.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R18)).length:=
  orbitWeightLower 9 ordinary8R18 [7,8,0,1,2,3,4,5,6] (by decide) (by decide) (by decide +kernel)
def ordinary8R19:Entry:=([254,124,120,112,96,64],0,504)
def ordinary8R19P:Split (Fin 9) 7 2:=⟨[0,1,2,3,4,5,6],[7,8],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary8R19Ok:Ord (graphOf 9 ordinary8R19) 8 6:=by
  exact chartI (n:=8) (k:=3) (literalSimple 9 ordinary8R19.1) (by decide) (by decide) ordinary8R19P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary8R19Weight:ordinary8R19.2.2≤(orbitList (finiteHost 9) (graphOf 9 ordinary8R19)).length:=
  orbitWeightLower 9 ordinary8R19 [0,7,8,1,2,3,4,5,6] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary8R19Ok
#print axioms ordinary8R19Weight
end A5.FiniteCheck
