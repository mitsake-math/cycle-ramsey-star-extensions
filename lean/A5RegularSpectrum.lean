import A5LargeSlotFormula
import A5AllTableTotals
import A5EightSpectra
namespace A5.Components
variable {V:Type} [DecidableEq V]
def ThreeBins(k a b h d:Nat):Nat:=if d=k then a else if d=k+1 then b else if d=k+2 then h else 0
theorem regularSpectrum(H:Host V){n k:Nat}(hk:3≤k)(hn:2*k≤n)(ord:H.all.length=CriticalSize n k)
    (reg:¬(n%2=1 ∧ n≤3*k))(d:Nat):
  let A:=allGraphs H.all H.nd;let J:=bridgeNumber H.all.length k;let L:=lowNumber H.all.length k
  let h:=topNumber H.all.length (k-1);let S:=countS A (fun G=>InSlot H G k)
  countS A (fun G=>DegreeEvent G n k d)=ThreeBins k (J-S) (L-h+S) h d:=by
  classical
  let A:=allGraphs H.all H.nd
  have range:¬(n%2=1 ∧ n<3*k):=by omega
  obtain ⟨lo,mid⟩:=twoDegreeCounts H hk hn ord range
  dsimp only at lo mid ⊢
  by_cases e:d=k
  · subst d;simpa [ThreeBins] using lo
  by_cases f:d=k+1
  · subst d;simpa [ThreeBins] using mid
  by_cases t:d=k+2
  · subst d;obtain ⟨nd,le,spec⟩:=prescriptionTopBin H hk hn ord reg
    have top:countS A (fun G=>DegreeEvent G n k (k+2))=topNumber H.all.length (k-1):=by
      apply Eq.trans _ le;apply countByEnumeration _ (allGraphsSize H.nd).1 _ _ nd
      intro G;rw [spec,allGraphsIff];constructor
      · exact fun ⟨s,q,r⟩=>⟨⟨s,fun x y _=>⟨H.full x,H.full y⟩⟩,q,r⟩
      · exact fun ⟨⟨s,_⟩,q,r⟩=>⟨s,q,r⟩
    simpa [A,ThreeBins] using top
  · have none:countS A (fun G=>DegreeEvent G n k d)=countS A (fun _=>False):=by
      apply countEq;intro G m;constructor
      · rintro ⟨feas,mx⟩
        have ex:¬(n%2=1 ∧ n=3*k ∧ Single G):=fun p=>reg ⟨p.1,Nat.le_of_eq p.2.1⟩
        have v:=numericalDegree H ((allGraphsIff H.nd G).mp m).1 hk hn ord range ex feas
        have vv:=SingleCount.maxUnique mx v
        by_cases a:SmallSupport G (n-1)
        · exact t (by simpa [layerD,a] using vv)
        · by_cases b:LowR H G k ∨ InSlot H G k
          · exact f (by simpa [layerD,a,b] using vv)
          · exact e (by simpa [layerD,a,b] using vv)
      · exact False.elim
    apply none.trans; simp [countS,ThreeBins,e,f,t]
theorem rowByCounts{n k N j l h s a b:Nat}(hk:3≤k)(hn:2*k≤n)(ord:N=CriticalSize n k)(reg:¬(n%2=1 ∧ n≤3*k))
  (jv:bridgeNumber N k=j)(lv:lowNumber N k=l)(hv:topNumber N (k-1)=h)
  (sv:let H:=finiteHost N;countS (allGraphs H.all H.nd) (fun G=>InSlot H G k)=s)
  (av:j-s=a)(bv:l-h+s=b):WholeRow n k N (ThreeBins k a b h):=by
  intro d;let H:=finiteHost N;have size:H.all.length=N:=by simp [H,finiteHost]
  have z:=regularSpectrum H hk hn (size.trans ord) reg d
  dsimp only at z sv
  rw [size,jv,lv,hv,sv,av,bv] at z;exact z
#print axioms regularSpectrum
end A5.Components
