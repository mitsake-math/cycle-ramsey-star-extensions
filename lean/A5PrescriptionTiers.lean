import A5CountingLayers
namespace A5.Components
variable {V:Type} [DecidableEq V]
def DegreeEvent(G:Graph V)(n k d:Nat):Prop:=Feasible G n k ∧ Maximum G n (2*k) d
theorem hsClasses(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)){G:Graph V}(sg:Simple G):
    (DegreeEvent G n k k ↔ BridgedR H G k ∧ ¬InSlot H G k) ∧
    (DegreeEvent G n k (k+1) ↔ (LowR H G k ∧ ¬SmallSupport G (n-1)) ∨ InSlot H G k):=by
  classical
  have sz:H.all.length=n-1+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  have rank:Feasible G n k ↔ LowR H G k ∨ BridgedR H G k:=rankFeasibility H sg hk hn ord range
  have low:=smallIsLow H sg hk hn sz
  have sep:=noLowJ (H:=H) (G:=G) (k:=k) (by omega)
  by_cases ok:Feasible G n k
  · by_cases ex:n%2=1 ∧ n=3*k ∧ Single G
    · have small:SmallSupport G (n-1):=by rw [smallByKey H];have c:=singleSupport H ex.2.2;omega
      have noJ:¬BridgedR H G k:=sep (low small)
      have noS:¬InSlot H G k:=fun h=>noJ h.1
      have q:=((HFS.mainUnconditional H sg hk hn ord).2 range).2.1 ex
      have p:¬Maximum G n (2*k) k:=fun h=>by have e:=SingleCount.maxUnique q h;omega
      have t:¬Maximum G n (2*k) (k+1):=fun h=>by have e:=SingleCount.maxUnique q h;omega
      simp [DegreeEvent,p,t,noJ,noS,small]
    · have mx:=numericalDegree H sg hk hn ord range ex ok
      have eq(d:Nat):DegreeEvent G n k d ↔ layerD H G n k=d:=⟨fun h=>SingleCount.maxUnique mx h.2,fun e=>⟨ok,e ▸ mx⟩⟩
      rw [eq,eq]
      by_cases sm:SmallSupport G (n-1)
      · have nj:¬BridgedR H G k:=sep (low sm);have ns:¬InSlot H G k:=fun h=>nj h.1
        simp [layerD,sm,nj,ns]
      · by_cases lo:LowR H G k
        · have nj:¬BridgedR H G k:=sep lo;have ns:¬InSlot H G k:=fun h=>nj h.1
          simp [layerD,sm,lo,nj,ns]
        · have br:BridgedR H G k:=(rank.mp ok).resolve_left lo
          by_cases slot:InSlot H G k <;> simp [layerD,sm,lo,br,slot]
  · have z:¬(LowR H G k ∨ BridgedR H G k):=fun g=>ok (rank.mpr g);have nl:¬LowR H G k:=fun x=>z (.inl x);have nj:¬BridgedR H G k:=fun x=>z (.inr x)
    have ns:¬InSlot H G k:=fun x=>nj x.1
    simp [DegreeEvent,ok,nl,nj,ns]
/-- J and S₀ here are exact cardinalities of the bridge and slot families, not an
uncertified implementation of the paper's separate scalar bridge/leaf recurrences. -/
theorem prescriptionTiers(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (range:¬(n%2=1 ∧ n<3*k)):
    let A:=allGraphs H.all H.nd
    let J:=countS A (fun G=>BridgedR H G k)
    let S:=countS A (fun G=>InSlot H G k)
    countS A (fun G=>DegreeEvent G n k k)=J-S ∧
      countS A (fun G=>DegreeEvent G n k (k+1))=lowNumber H.all.length k-topNumber H.all.length (k-1)+S:=by
  classical
  let A:=allGraphs H.all H.nd;let J:=fun G=>BridgedR H G k;let S:=fun G=>InSlot H G k
  let P:=fun G=>LowR H G k;let B:=fun G:Graph V=>SmallSupport G (n-1)
  have sz:H.all.length=n-1+(k-1):=by unfold CriticalSize at ord;split at ord <;> omega
  have sg(G:Graph V)(m:G∈A):Simple G:=(allGraphsIff H.nd G).mp m |>.1
  have c1:=countEq A (fun G=>DegreeEvent G n k k) (fun G=>J G ∧ ¬S G) (fun G m=>(hsClasses H hk hn ord range (sg G m)).1)
  have c2:=countEq A (fun G=>DegreeEvent G n k (k+1)) (fun G=>(P G ∧ ¬B G) ∨ S G) (fun G m=>(hsClasses H hk hn ord range (sg G m)).2)
  have d:=countDiff A J S (fun _ _ h=>h.1)
  have e:=countDiff A P B (fun G m=>smallIsLow H (sg G m) hk hn sz)
  have s:=countSplit A (fun G=>P G ∧ ¬B G) S (fun G _ hit slot=>noLowJ H (by omega) hit.1 slot.1)
  have l:countS A P=lowNumber H.all.length k:=(countEq A P (fun G=>graphRank G H.all<k) (fun G _=>by unfold P LowR;omega)).trans (lowCount H.nd k)
  have high:countS A B=topNumber H.all.length (k-1):=highCount H sz
  change countS A _=countS A J-countS A S ∧ countS A _=lowNumber _ _-topNumber _ _+countS A S
  rw [c1,c2,s];omega
#print axioms hsClasses
#print axioms prescriptionTiers
end A5.Components
