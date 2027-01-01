import A5AppQuadSevenC09
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem f1x672800 (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  apply h.fan 6 [0,1,2,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b5)
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b14)
  · exact (h.bs _ _ b17)
  · exact (h.bs _ _ b19)
theorem f1x1197088 (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  apply h.fan 6 [0,1,2,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b5)
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b14)
  · exact (h.bs _ _ b17)
  · exact (h.bs _ _ b20)
theorem f1x1590304 (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  apply h.fan 6 [0,1,2,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b5)
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b14)
  · exact (h.bs _ _ b19)
  · exact (h.bs _ _ b20)
theorem f1x1704992 (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  apply h.fan 6 [0,1,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b5)
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b17)
  · exact (h.bs _ _ b19)
  · exact (h.bs _ _ b20)
theorem f1x1720352 (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  apply h.fan 6 [0,2,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b5)
  · exact (h.bs _ _ b14)
  · exact (h.bs _ _ b17)
  · exact (h.bs _ _ b19)
  · exact (h.bs _ _ b20)
theorem f1x1721344 (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  apply h.fan 6 [1,2,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b14)
  · exact (h.bs _ _ b17)
  · exact (h.bs _ _ b19)
  · exact (h.bs _ _ b20)
end A5.App.FQuadSeven
