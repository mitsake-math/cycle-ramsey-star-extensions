import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9R04:Entry:=([254,252,248,240,224,832],0,15120)
def ordinary9R04P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R04Ok:Ord (graphOf 10 ordinary9R04) 9 6:=by
  exact chartII (n:=9) (k:=3) (literalSimple 10 ordinary9R04.1) (by decide) (by decide) ordinary9R04P 5 7 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary9R04Weight:ordinary9R04.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R04)).length:=
  orbitWeightLower 10 ordinary9R04 [5,6,7,8,9,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary9R05:Entry:=([254,252,248,240,224,832,0,0,512],0,15120)
def ordinary9R05P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R05Ok:Ord (graphOf 10 ordinary9R05) 9 6:=by
  exact chartII (n:=9) (k:=3) (literalSimple 10 ordinary9R05.1) (by decide) (by decide) ordinary9R05P 5 7 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary9R05Weight:ordinary9R05.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R05)).length:=
  orbitWeightLower 10 ordinary9R05 [5,6,7,8,9,0,1,2,3,4] (by decide) (by decide) (by decide +kernel)
def ordinary9R06:Entry:=([254,252,248,240,224,192],0,1260)
def ordinary9R06P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R06Ok:Ord (graphOf 10 ordinary9R06) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R06.1) (by decide) (by decide) ordinary9R06P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inl (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel))
theorem ordinary9R06Weight:ordinary9R06.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R06)).length:=
  orbitWeightLower 10 ordinary9R06 [6,7,8,9,0,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
def ordinary9R07:Entry:=([254,252,248,240,224,192,0,0,512],0,1260)
def ordinary9R07P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R07Ok:Ord (graphOf 10 ordinary9R07) 9 6:=by
  exact chartI (n:=9) (k:=3) (literalSimple 10 ordinary9R07.1) (by decide) (by decide) ordinary9R07P 6 7 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (.inr ⟨0,(by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)⟩)
theorem ordinary9R07Weight:ordinary9R07.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R07)).length:=
  orbitWeightLower 10 ordinary9R07 [6,7,8,9,0,1,2,3,4,5] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary9R07Ok
#print axioms ordinary9R07Weight
end A5.FiniteCheck
