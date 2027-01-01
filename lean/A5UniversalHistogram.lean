import A5AllSlotsScalar
import A5RegularSpectrum
namespace A5.Components
variable {V:Type} [DecidableEq V]
noncomputable def histogram(n k N d:Nat):Nat:=
  let m:=k-1;let J:=bridgeNumber N k;let L:=lowNumber N k;let h:=topNumber N m;let S:=paperS N m;let single:=1+pairsN N
  if n%2=1 ∧ n<3*k then (if d=2*k then single else 0)
  else if n%2=1 ∧ n=3*k then (if d=2*k then single else ThreeBins k (J-S) (L-h+S) (h-single) d)
  else ThreeBins k (J-S) (L-h+S) h d
theorem enumDegree(H:Host V){n k d v:Nat}(E:List (Graph V))(nd:E.Nodup)(len:E.length=v)
    (sp:∀G,G∈E ↔ Simple G ∧ Feasible G n k ∧ Maximum G n (2*k) d):
    countS (allGraphs H.all H.nd) (fun G=>DegreeEvent G n k d)=v:=by
  apply Eq.trans _ len;apply countByEnumeration _ (allGraphsSize H.nd).1 _ E nd
  intro G;rw [sp,allGraphsIff]
  exact ⟨fun ⟨s,f,mx⟩=>⟨⟨s,fun x y _=>⟨H.full x,H.full y⟩⟩,f,mx⟩,fun ⟨⟨s,_⟩,f,mx⟩=>⟨s,f,mx⟩⟩
theorem countNoDegree(H:Host V){n k d:Nat}(none:∀G:Graph V,Simple G→DegreeEvent G n k d→False):
    countS (allGraphs H.all H.nd) (fun G=>DegreeEvent G n k d)=0:=by
  let A:=allGraphs H.all H.nd
  calc
    _ = countS A (fun _=>False) := countEq A _ _ (fun G m=>⟨none G ((allGraphsIff H.nd G).mp m).1,False.elim⟩)
    _ = 0 := by simp [countS]
theorem allDegreeHistogram(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)(d:Nat):
  countS (allGraphs H.all H.nd) (fun G=>DegreeEvent G n k d)=histogram n k H.all.length d:=by
  classical
  let A:=allGraphs H.all H.nd
  have s0:countS A (fun G=>InSlot H G k)=paperS H.all.length (k-1):=by
    have z:=paperS0 H (k-1) (by omega);rwa [show k-1+1=k by omega] at z
  by_cases below:n%2=1 ∧ n<3*k
  · rw [histogram,if_pos below]
    by_cases e:d=2*k
    · subst d;rw [if_pos rfl];obtain ⟨nd,len,sp⟩:=SingleCount.balancedSpectrum H hk hn ord below.1 below.2
      exact enumDegree H _ nd len sp
    · rw [if_neg e];apply countNoDegree;intro G sg ev
      have z:=(HFS.mainUnconditional H sg hk hn ord).1 below
      exact e (SingleCount.maxUnique ev.2 (z.2 (z.1.mp ev.1)))
  by_cases eq:n%2=1 ∧ n=3*k
  · rw [histogram,if_neg below,if_pos eq]
    by_cases last:d=2*k
    · subst d;rw [if_pos rfl];exact enumDegree H _ (SingleCount.graphsND H.nd) (SingleCount.graphCount _) (SingleCount.oddEqualityBin H hk hn ord eq.1 eq.2)
    rw [if_neg last]
    obtain ⟨low,mid⟩:=twoDegreeCounts H hk hn ord below
    change countS A _=bridgeNumber H.all.length k-countS A (fun G=>InSlot H G k) at low
    change countS A _=lowNumber H.all.length k-topNumber H.all.length (k-1)+countS A (fun G=>InSlot H G k) at mid
    rw [s0] at low mid
    by_cases lo:d=k
    · subst d;simpa [ThreeBins] using low
    by_cases mi:d=k+1
    · subst d;simpa [ThreeBins] using mid
    by_cases hi:d=k+2
    · subst d;obtain ⟨L,nl,len,sp⟩:=equalityTopFamily H hk hn ord eq.1 eq.2;simpa [ThreeBins] using enumDegree H L nl len sp
    · simp only [ThreeBins,if_neg lo,if_neg mi,if_neg hi];apply countNoDegree;intro G sg ev
      by_cases single:Single G
      · exact last (SingleCount.maxUnique ev.2 (((HFS.mainUnconditional H sg hk hn ord).2 below).2.1 ⟨eq.1,eq.2,single⟩))
      have val:=numericalDegree H sg hk hn ord below (fun h=>single h.2.2) ev.1;have deg:=SingleCount.maxUnique ev.2 val
      by_cases a:SmallSupport G (n-1)
      · exact hi (by simpa [layerD,a] using deg)
      · by_cases b:LowR H G k ∨ InSlot H G k
        · exact mi (by simpa [layerD,a,b] using deg)
        · exact lo (by simpa [layerD,a,b] using deg)
  · have range:¬(n%2=1 ∧ n≤3*k):=by omega
    rw [histogram,if_neg below,if_neg eq]
    have f:=regularSpectrum H hk hn ord range d
    dsimp only at f
    change countS A _=ThreeBins k (bridgeNumber H.all.length k-countS A (fun G=>InSlot H G k))
      (lowNumber H.all.length k-topNumber H.all.length (k-1)+countS A (fun G=>InSlot H G k)) _ d at f
    rwa [s0] at f
#print axioms allDegreeHistogram
end A5.Components
