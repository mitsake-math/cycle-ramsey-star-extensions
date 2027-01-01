import A5TripleForestShapes
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem sixCycleMiddle(H:Host V){n:Nat}(hn:6≤n)(ord:H.all.length=CriticalSize n 3)(range:¬(n%2=1 ∧ n<9)):
    let A:=allGraphs H.all H.nd
    countS A (fun G=>DegreeEvent G n 3 3)=0 ∧
      countS A (fun G=>DegreeEvent G n 3 4)=countS A (fun G=>Feasible G n 3)-topNumber H.all.length 2:=by
  let A:=allGraphs H.all H.nd
  have same:=countEq A (fun G=>InSlot H G 3) (fun G=>BridgedR H G 3) (fun G g=>by
    change InSlot H G 3 ↔ BridgedR H G 3
    exact ⟨And.left,fun b=>⟨b,threeAllSlots H ((allGraphsIff H.nd G).mp g).1 b.1 b.2⟩⟩)
  have jc:countS A (fun G=>BridgedR H G 3)=bridgeNumber H.all.length 3:=bridgeCount H.nd 3
  have h:=twoDegreeCounts H (k:=3) (by decide) hn ord range
  have total:=actualFeasibleTotal H (k:=3) (by decide) hn ord range
  have size:H.all.length=(n-1)+(3-1):=by unfold CriticalSize at ord;split at ord <;> omega
  have diff:=countDiff A (fun G=>graphRank G H.all<3) (fun G=>SmallSupport G (n-1)) (fun G g sm=>by
    have low:LowR H G 3:=smallIsLow H ((allGraphsIff H.nd G).mp g).1 (by decide) hn size sm
    change graphRank G H.all≤2 at low;omega)
  have lo:countS A (fun G=>graphRank G H.all<3)=lowNumber H.all.length 3:=lowCount H.nd 3
  have hi:countS A (fun G=>SmallSupport G (n-1))=topNumber H.all.length 2:=highCount H (k:=3) size
  dsimp only at h total ⊢;change countS A _=0 ∧ countS A _=countS A _-topNumber H.all.length 2
  obtain ⟨first,second⟩:=h;rw [same,jc] at first second
  change countS A _=bridgeNumber H.all.length 3-bridgeNumber H.all.length 3 at first
  change countS A _=lowNumber H.all.length 3-topNumber H.all.length 2+bridgeNumber H.all.length 3 at second
  change countS A (fun G=>Feasible G n 3)=lowNumber H.all.length 3+bridgeNumber H.all.length 3 at total
  exact ⟨first.trans (Nat.sub_self _),by rw [second,total];omega⟩
def DegreeCard(n k N d count:Nat):Prop:=let H:=finiteHost N;countS (allGraphs H.all H.nd) (fun G=>DegreeEvent G n k d)=count
theorem concreteMiddle{n N total high b:Nat}(hn:6≤n)(ord:N=CriticalSize n 3)(range:¬(n%2=1 ∧ n<9))
    (f:FeasibleCard n 3 N total)(eq:topNumber N 2=high)(arith:total-high=b):
    DegreeCard n 3 N 4 b:=by
  let H:=finiteHost N;have sz:H.all.length=N:=by simp [H,finiteHost]
  have v:=(sixCycleMiddle H hn (sz.trans ord) range).2
  change countS (allGraphs H.all H.nd) (fun G=>Feasible G n 3)=total at f
  rw [f,sz,eq,arith] at v;exact v
theorem fiveMiddleBins:DegreeCard 6 3 7 4 2170 ∧ DegreeCard 8 3 9 4 10542 ∧ DegreeCard 9 3 10 4 20220 ∧
    DegreeCard 10 3 11 4 36300 ∧ DegreeCard 11 3 12 4 61765:=by
  obtain ⟨a,b,c,d,e,_,_,_⟩:=eightRegularTotals
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact concreteMiddle (by decide) (by decide +kernel) (by decide) a (by rw [Htwo];decide +kernel : topNumber 7 2=22) (by decide)
  · exact concreteMiddle (by decide) (by decide +kernel) (by decide) b (by rw [Htwo];decide +kernel : topNumber 9 2=37) (by decide)
  · exact concreteMiddle (by decide) (by decide +kernel) (by decide) c (by rw [Htwo];decide +kernel : topNumber 10 2=46) (by decide)
  · exact concreteMiddle (by decide) (by decide +kernel) (by decide) d (by rw [Htwo];decide +kernel : topNumber 11 2=56) (by decide)
  · exact concreteMiddle (by decide) (by decide +kernel) (by decide) e (by rw [Htwo];decide +kernel : topNumber 12 2=67) (by decide)
#print axioms sixCycleMiddle
#print axioms fiveMiddleBins
end A5.Components
