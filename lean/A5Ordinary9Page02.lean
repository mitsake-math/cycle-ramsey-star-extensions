import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9R08:Entry:=([510,252,248,240,224,192],0,15120)
def ordinary9R08P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R08Ok:Ord (graphOf 10 ordinary9R08) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R08.1) (by decide) (by decide) ordinary9R08P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R08Weight:ordinary9R08.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R08)).length:=
  orbitWeightLower 10 ordinary9R08 [0,8,9,6,7,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R09:Entry:=([1022,252,248,240,224,192],0,7560)
def ordinary9R09P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R09Ok:Ord (graphOf 10 ordinary9R09) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R09.1) (by decide) (by decide) ordinary9R09P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R09Weight:ordinary9R09.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R09)).length:=
  orbitWeightLower 10 ordinary9R09 [0,6,7,8,9,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R10:Entry:=([510,764,248,240,224,192],0,37800)
def ordinary9R10P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R10Ok:Ord (graphOf 10 ordinary9R10) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R10.1) (by decide) (by decide) ordinary9R10P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R10Weight:ordinary9R10.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R10)).length:=
  orbitWeightLower 10 ordinary9R10 [0,1,8,9,6,7,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R11:Entry:=([510,252,248,240,224,192,512],0,30240)
def ordinary9R11P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R11Ok:Ord (graphOf 10 ordinary9R11) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R11.1) (by decide) (by decide) ordinary9R11P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R11Weight:ordinary9R11.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R11)).length:=
  orbitWeightLower 10 ordinary9R11 [0,6,7,8,9,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary9R11Ok
#print axioms ordinary9R11Weight
end A5.FiniteCheck
