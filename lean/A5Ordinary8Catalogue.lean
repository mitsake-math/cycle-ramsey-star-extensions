import A5OrdinaryTotals
import A5Ordinary8Page00
import A5Ordinary8Page01
import A5Ordinary8Page02
import A5Ordinary8Page03
import A5Ordinary8Page04
import A5Ordinary8Page05
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary8List:List Entry:=[ordinary8R00,ordinary8R01,ordinary8R02,ordinary8R03,ordinary8R04,ordinary8R05,ordinary8R06,ordinary8R07,ordinary8R08,ordinary8R09,ordinary8R10,ordinary8R11,ordinary8R12,ordinary8R13,ordinary8R14,ordinary8R15,ordinary8R16,ordinary8R17,ordinary8R18,ordinary8R19,ordinary8R20,ordinary8R21,ordinary8R22,ordinary8R23]
theorem ordinary8ListSafe:∀p,p∈ordinary8List→Ord (graphOf 9 p) 8 6:=by
  intro p m; simp only [ordinary8List,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ordinary8R00Ok
  · exact ordinary8R01Ok
  · exact ordinary8R02Ok
  · exact ordinary8R03Ok
  · exact ordinary8R04Ok
  · exact ordinary8R05Ok
  · exact ordinary8R06Ok
  · exact ordinary8R07Ok
  · exact ordinary8R08Ok
  · exact ordinary8R09Ok
  · exact ordinary8R10Ok
  · exact ordinary8R11Ok
  · exact ordinary8R12Ok
  · exact ordinary8R13Ok
  · exact ordinary8R14Ok
  · exact ordinary8R15Ok
  · exact ordinary8R16Ok
  · exact ordinary8R17Ok
  · exact ordinary8R18Ok
  · exact ordinary8R19Ok
  · exact ordinary8R20Ok
  · exact ordinary8R21Ok
  · exact ordinary8R22Ok
  · exact ordinary8R23Ok
theorem ordinary8ListLow:∀p,p∈ordinary8List→p.2.2≤(orbitList (finiteHost 9) (graphOf 9 p)).length:=by
  intro p m; simp only [ordinary8List,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ordinary8R00Weight
  · exact ordinary8R01Weight
  · exact ordinary8R02Weight
  · exact ordinary8R03Weight
  · exact ordinary8R04Weight
  · exact ordinary8R05Weight
  · exact ordinary8R06Weight
  · exact ordinary8R07Weight
  · exact ordinary8R08Weight
  · exact ordinary8R09Weight
  · exact ordinary8R10Weight
  · exact ordinary8R11Weight
  · exact ordinary8R12Weight
  · exact ordinary8R13Weight
  · exact ordinary8R14Weight
  · exact ordinary8R15Weight
  · exact ordinary8R16Weight
  · exact ordinary8R17Weight
  · exact ordinary8R18Weight
  · exact ordinary8R19Weight
  · exact ordinary8R20Weight
  · exact ordinary8R21Weight
  · exact ordinary8R22Weight
  · exact ordinary8R23Weight
theorem ordinary8x6Complete:OrdinaryCatalogue 8 6 9 ordinary8List:=
  ordinaryLowerExhaust 8 3 9 ordinary8List (by decide) (by decide) (by decide) (signatureDistinct _ _ (by decide +kernel)) ordinary8ListSafe ordinary8ListLow (by rw [ordinaryEightTotal];decide +kernel)
theorem ordinary8x6Count:ordinary8List.length=24:=rfl
#print axioms ordinary8x6Complete
end A5.FiniteCheck
