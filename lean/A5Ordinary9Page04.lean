import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9R16:Entry:=([254,252,248,240,224,192,256,512],0,2520)
def ordinary9R16P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R16Ok:Ord (graphOf 10 ordinary9R16) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R16.1) (by decide) (by decide) ordinary9R16P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R16Weight:ordinary9R16.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R16)).length:=
  orbitWeightLower 10 ordinary9R16 [6,7,8,9,0,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R17:Entry:=([254,252,248,240,224,192,256,0,512],0,5040)
def ordinary9R17P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R17Ok:Ord (graphOf 10 ordinary9R17) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R17.1) (by decide) (by decide) ordinary9R17P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨6,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R17Weight:ordinary9R17.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R17)).length:=
  orbitWeightLower 10 ordinary9R17 [6,7,8,9,0,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R18:Entry:=([254,252,248,240,224,192,768,0,512],0,2520)
def ordinary9R18P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R18Ok:Ord (graphOf 10 ordinary9R18) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R18.1) (by decide) (by decide) ordinary9R18P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨6,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R18Weight:ordinary9R18.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R18)).length:=
  orbitWeightLower 10 ordinary9R18 [6,7,8,9,0,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R19:Entry:=([254,252,248,240,224,192,128],0,45)
def ordinary9R19P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R19Ok:Ord (graphOf 10 ordinary9R19) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R19.1) (by decide) (by decide) ordinary9R19P 0 0 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R19Weight:ordinary9R19.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R19)).length:=
  orbitWeightLower 10 ordinary9R19 [8,9,0,1,2,3,4,5,6,7] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary9R19Ok
#print axioms ordinary9R19Weight
end A5.FiniteCheck
