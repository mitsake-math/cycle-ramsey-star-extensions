import A5AnchoredTripleSlots
namespace A5.Components
open TCount
variable {V:Type} [DecidableEq V]
theorem smallPathTotal(H:Host V):countS (allGraphs H.all H.nd) (fun G=>PathSlot G 4)=binom H.all.length 6*150:=by
  apply countSupportFactor
  · intro G sg p;exact (BShapeSizes H sg 4 (by decide)).1 p
  · intro X h;exact fixedDoubleThree X ((subsSound h).1.nodup H.nd) (subsSound h).2
theorem mThreeS0(H:Host V):countS (allGraphs H.all H.nd) (fun G=>InSlot H G 4)=
  numberA H.all.length 4+binom H.all.length 6*150+numberOutside H.all.length 3 4:=by
  have h:=splitSlotNumber H 4 (by decide);dsimp only at h
  have d:=outerGlobalCount .matching H 3 (by decide) (by decide)
  change countS _ (fun G=>DoubleEdgeSlot G 4)=numberOutside H.all.length 3 4 at d
  rwa [smallPathTotal H,d] at h
#print axioms mThreeS0
end A5.Components
