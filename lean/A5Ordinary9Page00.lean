import A5OrdinaryLowerCover
import A5OrdinaryChartWitness
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9R00:Entry:=([614,408,408,608,608,384,384,512],0,3150)
def ordinary9R00P:Split (Fin 10) 5 5:=⟨[0,3,4,7,8],[1,2,5,6,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R00Ok:Ord (graphOf 10 ordinary9R00) 9 6:=by
  exact chartT (n:=9) (k:=3) (literalSimple 10 ordinary9R00.1) (by decide) (by decide) ordinary9R00P 8 9 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary9R00Weight:ordinary9R00.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R00)).length:=
  orbitWeightLower 10 ordinary9R00 [8,9,0,3,4,7,1,2,5,6] (by decide) (by decide) (by decide +kernel)
def ordinary9R01:Entry:=([614,408,408,608,608,384,384,512,512],0,126)
def ordinary9R01P:Split (Fin 10) 5 5:=⟨[0,3,4,7,8],[1,2,5,6,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R01Ok:Ord (graphOf 10 ordinary9R01) 9 6:=by
  exact chartT (n:=9) (k:=3) (literalSimple 10 ordinary9R01.1) (by decide) (by decide) ordinary9R01P 0 1 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary9R01Weight:ordinary9R01.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R01)).length:=
  orbitWeightLower 10 ordinary9R01 [0,3,4,7,8,1,2,5,6,9] (by decide) (by decide) (by decide +kernel)
def ordinary9R02:Entry:=([254,252,248,240,864,128,128],0,37800)
def ordinary9R02P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R02Ok:Ord (graphOf 10 ordinary9R02) 9 6:=by
  exact chartII (n:=9) (k:=3) (literalSimple 10 ordinary9R02.1) (by decide) (by decide) ordinary9R02P 4 7 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary9R02Weight:ordinary9R02.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R02)).length:=
  orbitWeightLower 10 ordinary9R02 [4,7,5,6,8,9,0,1,2,3] (by decide) (by decide) (by decide +kernel)
def ordinary9R03:Entry:=([254,252,248,240,864,128,128,0,512],0,37800)
def ordinary9R03P:Split (Fin 10) 8 2:=⟨[0,1,2,3,4,5,6,7],[8,9],by decide,by decide,by decide,by decide,by decide⟩
theorem ordinary9R03Ok:Ord (graphOf 10 ordinary9R03) 9 6:=by
  exact chartII (n:=9) (k:=3) (literalSimple 10 ordinary9R03.1) (by decide) (by decide) ordinary9R03P 4 7 5 6 (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel) (by first | decide +kernel | simp only [OneCross,BluePair,rel,ComplementGraph,Pair] <;> decide +kernel)
theorem ordinary9R03Weight:ordinary9R03.2.2≤(orbitList (finiteHost 10) (graphOf 10 ordinary9R03)).length:=
  orbitWeightLower 10 ordinary9R03 [4,7,5,6,8,9,0,1,2,3] (by decide) (by decide) (by decide +kernel)
#print axioms ordinary9R03Ok
#print axioms ordinary9R03Weight
end A5.FiniteCheck
