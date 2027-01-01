import A5OddBelowTotals
import A5ThreeSpectrum
import A5MatchingFactorial
namespace A5.Components
def WholeRow(n k N:Nat)(f:Nat→Nat):Prop:=∀d,DegreeCard n k N d (f d)
theorem regularFull{n N total h:Nat}(hn:6≤n)(ord:N=CriticalSize n 3)(rr:¬(n%2=1 ∧ n<9))
    (f:FeasibleCard n 3 N total)(hc:topNumber N 2=h): WholeRow n 3 N (RowFormula n N total h):=by
  intro d
  let H:=finiteHost N;have sz:H.all.length=N:=by simp [H,finiteHost]
  have e:=threeRow H hn (sz.trans ord) rr d
  dsimp only at e
  change countS (allGraphs H.all H.nd) (fun G=>Feasible G n 3)=total at f
  rw [f,sz,hc] at e;exact e
theorem belowFull{n k N t:Nat}(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)(odd:n%2=1)(sm:n<3*k)
    (f:FeasibleCard n k N t): WholeRow n k N (fun d=>if d=2*k then t else 0):=by
  classical
  let H:=finiteHost N;have sz:H.all.length=N:=by simp [H,finiteHost]
  let A:=allGraphs H.all H.nd
  intro d
  change countS A (fun G=>DegreeEvent G n k d)=(if d=2*k then t else 0)
  have maxOf(G:Graph (Fin N))(mem:G∈A)(ok:Feasible G n k):Maximum G n (2*k) (2*k):=by
    have spec:=(HFS.mainUnconditional H ((allGraphsIff H.nd G).mp mem).1 hk hn (sz.trans ord)).1 ⟨odd,sm⟩
    exact spec.2 (spec.1.mp ok)
  by_cases eq:d=2*k
  · subst d;rw [if_pos rfl]
    apply Eq.trans _ f;apply countEq;intro G m
    exact ⟨fun e=>e.1,fun e=>⟨e,maxOf G m e⟩⟩
  · rw [if_neg eq]
    calc
      _ = countS A (fun _=>False) := by
        apply countEq;intro G m;exact ⟨fun e=>eq (SingleCount.maxUnique e.2 (maxOf G m e.1)),False.elim⟩
      _ = 0 := by simp [countS]
/-- Every degree bin, with zero counts outside the stated formula, for eight actual labelled spectra. -/
theorem eightSpectra:
    WholeRow 6 3 7 (RowFormula 6 7 2192 22) ∧ WholeRow 7 3 10 (fun d=>if d=6 then 46 else 0) ∧
    WholeRow 8 3 9 (RowFormula 8 9 10579 37) ∧ WholeRow 9 3 10 (RowFormula 9 10 20266 46) ∧
    WholeRow 10 3 11 (RowFormula 10 11 36356 56) ∧ WholeRow 11 3 12 (RowFormula 11 12 61832 67) ∧
    WholeRow 9 4 14 (fun d=>if d=8 then 92 else 0) ∧ WholeRow 11 4 14 (fun d=>if d=8 then 92 else 0):=by
  obtain ⟨a,c,d,e,f,_,_,_⟩:=eightRegularTotals
  obtain ⟨b,i,j⟩:=oddThreeTotals
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact regularFull (by decide) (by decide +kernel) (by decide) a (by rw [Htwo];decide +kernel)
  · exact belowFull (by decide) (by decide) (by decide +kernel) (by decide) (by decide) b
  · exact regularFull (by decide) (by decide +kernel) (by decide) c (by rw [Htwo];decide +kernel)
  · exact regularFull (by decide) (by decide +kernel) (by decide) d (by rw [Htwo];decide +kernel)
  · exact regularFull (by decide) (by decide +kernel) (by decide) e (by rw [Htwo];decide +kernel)
  · exact regularFull (by decide) (by decide +kernel) (by decide) f (by rw [Htwo];decide +kernel)
  · exact belowFull (by decide) (by decide) (by decide +kernel) (by decide) (by decide) i
  · exact belowFull (by decide) (by decide) (by decide +kernel) (by decide) (by decide) j
#print axioms eightSpectra
end A5.Components
