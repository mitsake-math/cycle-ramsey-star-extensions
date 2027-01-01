import A5OrdinaryTotals
import A5Ordinary9Page00
import A5Ordinary9Page01
import A5Ordinary9Page02
import A5Ordinary9Page03
import A5Ordinary9Page04
import A5Ordinary9Page05
import A5Ordinary9Page06
namespace A5.FiniteCheck
open Equality Components
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
def ordinary9List:List Entry:=[ordinary9R00,ordinary9R01,ordinary9R02,ordinary9R03,ordinary9R04,ordinary9R05,ordinary9R06,ordinary9R07,ordinary9R08,ordinary9R09,ordinary9R10,ordinary9R11,ordinary9R12,ordinary9R13,ordinary9R14,ordinary9R15,ordinary9R16,ordinary9R17,ordinary9R18,ordinary9R19,ordinary9R20,ordinary9R21,ordinary9R22,ordinary9R23,ordinary9R24,ordinary9R25]
theorem ordinary9ListSafe:∀p,p∈ordinary9List→Ord (graphOf 10 p) 9 6:=by
  intro p m; simp only [ordinary9List,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ordinary9R00Ok
  · exact ordinary9R01Ok
  · exact ordinary9R02Ok
  · exact ordinary9R03Ok
  · exact ordinary9R04Ok
  · exact ordinary9R05Ok
  · exact ordinary9R06Ok
  · exact ordinary9R07Ok
  · exact ordinary9R08Ok
  · exact ordinary9R09Ok
  · exact ordinary9R10Ok
  · exact ordinary9R11Ok
  · exact ordinary9R12Ok
  · exact ordinary9R13Ok
  · exact ordinary9R14Ok
  · exact ordinary9R15Ok
  · exact ordinary9R16Ok
  · exact ordinary9R17Ok
  · exact ordinary9R18Ok
  · exact ordinary9R19Ok
  · exact ordinary9R20Ok
  · exact ordinary9R21Ok
  · exact ordinary9R22Ok
  · exact ordinary9R23Ok
  · exact ordinary9R24Ok
  · exact ordinary9R25Ok
theorem ordinary9ListLow:∀p,p∈ordinary9List→p.2.2≤(orbitList (finiteHost 10) (graphOf 10 p)).length:=by
  intro p m; simp only [ordinary9List,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ordinary9R00Weight
  · exact ordinary9R01Weight
  · exact ordinary9R02Weight
  · exact ordinary9R03Weight
  · exact ordinary9R04Weight
  · exact ordinary9R05Weight
  · exact ordinary9R06Weight
  · exact ordinary9R07Weight
  · exact ordinary9R08Weight
  · exact ordinary9R09Weight
  · exact ordinary9R10Weight
  · exact ordinary9R11Weight
  · exact ordinary9R12Weight
  · exact ordinary9R13Weight
  · exact ordinary9R14Weight
  · exact ordinary9R15Weight
  · exact ordinary9R16Weight
  · exact ordinary9R17Weight
  · exact ordinary9R18Weight
  · exact ordinary9R19Weight
  · exact ordinary9R20Weight
  · exact ordinary9R21Weight
  · exact ordinary9R22Weight
  · exact ordinary9R23Weight
  · exact ordinary9R24Weight
  · exact ordinary9R25Weight
theorem ordinary9x6Complete:OrdinaryCatalogue 9 6 10 ordinary9List:=
  ordinaryLowerExhaust 9 3 10 ordinary9List (by decide) (by decide) (by decide) (signatureDistinct _ _ (by decide +kernel)) ordinary9ListSafe ordinary9ListLow (by rw [ordinaryNineTotal];decide +kernel)
theorem ordinary9x6Count:ordinary9List.length=26:=rfl
#print axioms ordinary9x6Complete
end A5.FiniteCheck
