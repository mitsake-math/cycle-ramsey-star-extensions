import A5MotifCounting
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
def numberOutside(N m w:Nat):Nat:=binom N (m+w)*(binom (m+w) w*(ordinaryC m*3))
theorem splitSlotNumber(H:Host V)(k:Nat)(hk:4≤k):
    let A:=allGraphs H.all H.nd
    countS A (fun G=>InSlot H G k)=numberA H.all.length k+countS A (fun G=>PathSlot G k)+countS A (fun G=>DoubleEdgeSlot G k):=by
  let A:=allGraphs H.all H.nd
  have d:=countEq A (fun G=>InSlot H G k) (fun G=>(TestA G k ∨ PathSlot G k) ∨ DoubleEdgeSlot G k) (fun G h=>by
    have sg:=((allGraphsIff H.nd G).mp h).1;dsimp only;rw [slotExactly H sg (by omega),testBShapes sg k,or_assoc])
  have ab:=countSplit A (fun G=>TestA G k) (fun G=>PathSlot G k) (fun G t a p=>(disjointABShapes H ((allGraphsIff H.nd G).mp t).1 hk).1 a p)
  have md:=countSplit A (fun G=>TestA G k ∨ PathSlot G k) (fun G=>DoubleEdgeSlot G k) (fun G t u p=>by
    obtain ⟨_,r,s⟩:=disjointABShapes H ((allGraphsIff H.nd G).mp t).1 hk;exact u.elim (fun a=>r a p) (fun a=>s a p))
  dsimp only at d ⊢;rw [d,md,ab];rw [show countS A (fun G=>TestA G k)=numberA H.all.length k from testACount H k (by omega)]
theorem largeS0(H:Host V)(m:Nat)(hm:4≤m):
    countS (allGraphs H.all H.nd) (fun G=>InSlot H G (m+1))=
    numberA H.all.length (m+1)+numberOutside H.all.length m 3+numberOutside H.all.length m 4:=by
  have e:=splitSlotNumber H (m+1) (by omega);dsimp only at e
  have px:=outerGlobalCount .path H m (by omega) (by change 3<m;omega)
  have dx:=outerGlobalCount .matching H m (by omega) (by change 2<m;omega)
  change countS _ (fun G=>PathSlot G (m+1))=numberOutside H.all.length m 3 at px
  change countS _ (fun G=>DoubleEdgeSlot G (m+1))=numberOutside H.all.length m 4 at dx
  rwa [px,dx] at e
#print axioms largeS0
end A5.Components
