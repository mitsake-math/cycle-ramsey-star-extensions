import A5SixCycleBins
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem threeDegreeChoice(H:Host V){n d:Nat}(hn:6≤n)(ord:H.all.length=CriticalSize n 3)(range:¬(n%2=1 ∧ n<9))
    {G:Graph V}(sg:Simple G)(ok:Feasible G n 3)(mx:Maximum G n 6 d):d=4 ∨ d=5 ∨ (n%2=1 ∧ n=9 ∧ Single G ∧ d=6):=by
  classical
  by_cases spec:n%2=1 ∧ n=3*3 ∧ Single G
  · exact .inr (.inr ⟨spec.1,spec.2.1,spec.2.2,SingleCount.maxUnique mx (((HFS.mainUnconditional H sg (k:=3) (by decide) hn ord).2 range).2.1 spec)⟩)
  · have value:=numericalDegree H sg (k:=3) (by decide) hn ord range spec ok
    by_cases sm:SmallSupport G (n-1)
    · exact .inr (.inl (SingleCount.maxUnique mx (by simpa [layerD,sm] using value)))
    · have lo:LowR H G 3 ∨ InSlot H G 3:=by
        rcases (rankFeasibility H sg (k:=3) (by decide) hn ord range).mp ok with h|br
        · exact .inl h
        · exact .inr ⟨br,threeAllSlots H sg br.1 br.2⟩
      exact .inl (SingleCount.maxUnique mx (by simpa [layerD,sm,lo] using value))
theorem countByEnumeration{A:Type}(L:List A)(nd:L.Nodup)(P:A→Prop)(C:List A)(nc:C.Nodup)
    (lookup:∀x,x∈C ↔ x∈L ∧ P x):countS L P=C.length:=by
  classical
  let S:=L.filter (fun x=>@decide (P x) (Classical.propDecidable _));have ns:S.Nodup:=nd.filter _
  have eq(x:A):x∈S ↔ x∈C:=by simp [S,lookup x]
  exact Nat.le_antisymm (size_le ns (fun x h=>(eq x).mp h)) (size_le nc (fun x h=>(eq x).mpr h))
def RowFormula(n N total H d:Nat):Nat:=if d=4 then total-H else if d=5 then H-(if n=9 then 1+pairsN N else 0) else if n=9 ∧ d=6 then 1+pairsN N else 0
theorem threeRow(H:Host V){n:Nat}(hn:6≤n)(ord:H.all.length=CriticalSize n 3)(range:¬(n%2=1 ∧ n<9))(d:Nat):
    let A:=allGraphs H.all H.nd
    countS A (fun G=>DegreeEvent G n 3 d)=RowFormula n H.all.length (countS A (fun G=>Feasible G n 3)) (topNumber H.all.length 2) d:=by
  classical
  let A:=allGraphs H.all H.nd;let P:=fun (d:Nat)(G:Graph V)=>DegreeEvent G n 3 d
  have en(d c:Nat)(l:List (Graph V))(nd:l.Nodup)(le:l.length=c)(spec:∀G,G∈l ↔ Simple G ∧ P d G):countS A (P d)=c:=by
    apply Eq.trans _ le;apply countByEnumeration A (allGraphsSize _).1 _ l nd;intro G;rw [spec,allGraphsIff]
    constructor
    · rintro ⟨s,x⟩;exact ⟨⟨s,fun a b _=>⟨H.full a,H.full b⟩⟩,x⟩
    · exact fun ⟨⟨s,_⟩,x⟩=>⟨s,x⟩
  dsimp only
  by_cases four:d=4
  · subst d;simpa [RowFormula] using (sixCycleMiddle H hn ord range).2
  by_cases five:d=5
  · subst d;by_cases n9:n=9
    · obtain ⟨l,nd,len,sp⟩:=equalityTopFamily H (k:=3) (by decide) hn ord (by omega) n9
      subst n;simpa [RowFormula,P,A] using en _ _ l nd len sp
    · have region:¬(n%2=1 ∧ n≤3*3):=by omega
      obtain ⟨nd,len,sp⟩:=prescriptionTopBin H (k:=3) (by decide) hn ord region
      simpa [RowFormula,n9] using en _ _ _ nd len sp
  by_cases last:n=9 ∧ d=6
  · obtain ⟨rfl,rfl⟩:=last
    have e:=en _ _ _ (SingleCount.graphsND H.nd) (SingleCount.graphCount H.all) (SingleCount.oddEqualityBin H (k:=3) (by decide) hn ord (by decide) rfl)
    simpa [RowFormula] using e
  · have z:=countEq A (P d) (fun _=>False) (fun G m=>by
      constructor
      · intro p;rcases threeDegreeChoice H hn ord range ((allGraphsIff H.nd G).mp m).1 p.1 p.2 with f|g|⟨_,nn,_,dd⟩
        · exact four f
        · exact five g
        · exact last ⟨nn,dd⟩
      · exact False.elim)
    calc
      _ = countS A (fun _=>False) := z
      _ = _ := by simp [countS,RowFormula,four,five,last]
#print axioms threeRow
end A5.Components
