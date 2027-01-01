import A5LargeSafe
import A5CertifiedMain
namespace A5
open TCount
variable {V:Type} [DecidableEq V]
theorem verifiedPartition (H:Host V){F:Graph V}{n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (ord:H.all.length=CriticalSize n k)(big:7≤n):PartitionTheorem F n k:=by
  have br:BrandtInput V:=brandtFromHamiltonian (hfsFromPenultimate HFS.hfsPenultimateCertified)
  have ram:=evenRamseyFromBrandt br
  apply partitionFromStart hk hn big
  apply startFromResidual H hk hn ord
  intro R B safe hard
  by_cases eq:n=2*k
  · subst n
    have four:4≤k:=by omega
    have part:DiagonalPartition F k:=by
      apply diagonalFromPrevious H four ord br _ F
      intro D sd
      have ev:(2*k)%2=0:=by omega
      have sz:H.all.length=3*k-2:=by simp [CriticalSize,ev] at ord;omega
      exact ram H D sd (2*(k-1)+2) (k-1) (by omega) (by omega) (by omega) (by omega)
    exact ⟨.inl (by omega),(part R B safe).imp_right (fun h=>⟨rfl,h⟩)⟩
  · have strict:2*k<n:=by omega
    obtain ⟨⟨c⟩,no⟩:=nearFromClassical br (erdosGallaiProved V) ram H hk strict ord R B safe hard
    obtain ⟨par,raw⟩:=unequalRaw H hk strict ord safe c no
    exact ⟨par,.inl raw⟩
omit [DecidableEq V] in
theorem tSafe {F R B:Graph V}{n k:Nat}(o:Old F R B)(hk:1≤k)(odd:n%2=1)(t:TShape R B k):Safe F R B n (2*k):=by
  obtain ⟨e,ok,compat,_⟩:=encodeT o t
  have s:=allMarksSafe hk odd t.p e ok
  have r:R=red t.p e:=funext (fun x=>funext (fun y=>propext (compat.1 x y)))
  have b:B=blue t.p e:=funext (fun x=>funext (fun y=>propext (compat.2 x y)))
  refine ⟨o.1,o.2.1,o.2.2.1,o.2.2.2,?_,?_⟩
  · exact r ▸ s.2.2.2.2.1
  · exact b ▸ s.2.2.2.2.2
theorem allTemplateShapes (H:Host V){F R B:Graph V}(o:Old F R B){n k:Nat}(hk:3≤k)(hn:2*k≤n)
    (ord:H.all.length=CriticalSize n k)(big:7≤n):
    Safe F R B n (2*k) ↔
      (n%2=1 ∧ n≤3*k ∧ Nonempty (TShape R B k)) ∨
      ((n%2=0 ∨ 3*k≤n) ∧ (Nonempty (Large R B n k) ∨ (n=2*k ∧ Nonempty (Large B R n k)))):=by
  constructor
  · exact verifiedPartition H hk hn ord big R B
  intro h;rcases h with ⟨odd,_,⟨t⟩⟩|⟨_,s⟩
  · exact tSafe o (by omega) odd t
  rcases s with left|⟨eq,op⟩
  · exact left.elim (largeSafe o hk hn)
  · subst n
    have rev:Old F B R:=⟨o.2.1,o.1,fun x y h=>(o.2.2.1 x y h).symm,fun x y=>(o.2.2.2 x y).trans and_comm⟩
    exact op.elim (fun l=>swapSafe (largeSafe rev hk hn l))
#print axioms tSafe
#print axioms verifiedPartition
#print axioms allTemplateShapes
end A5
