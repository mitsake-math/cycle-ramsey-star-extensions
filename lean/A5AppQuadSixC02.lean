import A5AppQuadSixC01
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem f1x3456 (b7:B 1 4) (b8:B 1 5) (b10:B 2 4) (b11:B 2 5) : False:=h.nb 1 4 2 5 (by decide) b7 (h.bs _ _ b10) b11 (h.bs _ _ b8)
theorem f1x12672 (b7:B 1 4) (b8:B 1 5) (b12:B 3 4) (b13:B 3 5) : False:=h.nb 1 4 3 5 (by decide) b7 (h.bs _ _ b12) b13 (h.bs _ _ b8)
theorem f1x23040 (b9:B 2 3) (b11:B 2 5) (b12:B 3 4) (b14:B 4 5) : False:=h.nb 2 3 4 5 (by decide) b9 b12 b14 (h.bs _ _ b11)
theorem f1x26112 (b9:B 2 3) (b10:B 2 4) (b13:B 3 5) (b14:B 4 5) : False:=h.nb 2 3 5 4 (by decide) b9 b13 (h.bs _ _ b14) (h.bs _ _ b10)
theorem f1x15360 (b10:B 2 4) (b11:B 2 5) (b12:B 3 4) (b13:B 3 5) : False:=h.nb 2 4 3 5 (by decide) b10 (h.bs _ _ b12) b13 (h.bs _ _ b11)
theorem f1x15 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  apply h.fan 0 [1,2,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
theorem f1x23 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  apply h.fan 0 [1,2,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b4
theorem f1x27 (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  apply h.fan 0 [1,2,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b3
  · exact b4
theorem f1x29 (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  apply h.fan 0 [1,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact b0
  · exact b2
  · exact b3
  · exact b4
theorem f1x30 (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  apply h.fan 0 [2,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact b1
  · exact b2
  · exact b3
  · exact b4
theorem f1x225 (b0:B 0 1) (b5:B 1 2) (b6:B 1 3) (b7:B 1 4) : False:=by
  apply h.fan 1 [0,2,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b5
  · exact b6
  · exact b7
theorem f1x353 (b0:B 0 1) (b5:B 1 2) (b6:B 1 3) (b8:B 1 5) : False:=by
  apply h.fan 1 [0,2,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b5
  · exact b6
  · exact b8
theorem f1x417 (b0:B 0 1) (b5:B 1 2) (b7:B 1 4) (b8:B 1 5) : False:=by
  apply h.fan 1 [0,2,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b5
  · exact b7
  · exact b8
theorem f1x449 (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  apply h.fan 1 [0,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b6
  · exact b7
  · exact b8
theorem f1x480 (b5:B 1 2) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  apply h.fan 1 [2,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact b5
  · exact b6
  · exact b7
  · exact b8
theorem f1x1570 (b1:B 0 2) (b5:B 1 2) (b9:B 2 3) (b10:B 2 4) : False:=by
  apply h.fan 2 [0,1,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact (h.bs _ _ b5)
  · exact b9
  · exact b10
theorem f1x2594 (b1:B 0 2) (b5:B 1 2) (b9:B 2 3) (b11:B 2 5) : False:=by
  apply h.fan 2 [0,1,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact (h.bs _ _ b5)
  · exact b9
  · exact b11
theorem f1x3106 (b1:B 0 2) (b5:B 1 2) (b10:B 2 4) (b11:B 2 5) : False:=by
  apply h.fan 2 [0,1,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact (h.bs _ _ b5)
  · exact b10
  · exact b11
theorem f1x3586 (b1:B 0 2) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  apply h.fan 2 [0,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact b9
  · exact b10
  · exact b11
theorem f1x3616 (b5:B 1 2) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  apply h.fan 2 [1,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b5)
  · exact b9
  · exact b10
  · exact b11
theorem f1x4676 (b2:B 0 3) (b6:B 1 3) (b9:B 2 3) (b12:B 3 4) : False:=by
  apply h.fan 3 [0,1,2,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b6)
  · exact (h.bs _ _ b9)
  · exact b12
theorem f1x8772 (b2:B 0 3) (b6:B 1 3) (b9:B 2 3) (b13:B 3 5) : False:=by
  apply h.fan 3 [0,1,2,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b6)
  · exact (h.bs _ _ b9)
  · exact b13
theorem f1x12356 (b2:B 0 3) (b6:B 1 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  apply h.fan 3 [0,1,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b6)
  · exact b12
  · exact b13
theorem f1x12804 (b2:B 0 3) (b9:B 2 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  apply h.fan 3 [0,2,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b9)
  · exact b12
  · exact b13
theorem f1x12864 (b6:B 1 3) (b9:B 2 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  apply h.fan 3 [1,2,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b6)
  · exact (h.bs _ _ b9)
  · exact b12
  · exact b13
theorem f1x5256 (b3:B 0 4) (b7:B 1 4) (b10:B 2 4) (b12:B 3 4) : False:=by
  apply h.fan 4 [0,1,2,3] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b12)
theorem f1x17544 (b3:B 0 4) (b7:B 1 4) (b10:B 2 4) (b14:B 4 5) : False:=by
  apply h.fan 4 [0,1,2,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b10)
  · exact b14
theorem f1x20616 (b3:B 0 4) (b7:B 1 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  apply h.fan 4 [0,1,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b12)
  · exact b14
theorem f1x21512 (b3:B 0 4) (b10:B 2 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  apply h.fan 4 [0,2,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b12)
  · exact b14
theorem f1x21632 (b7:B 1 4) (b10:B 2 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  apply h.fan 4 [1,2,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b10)
  · exact (h.bs _ _ b12)
  · exact b14
theorem f1x10512 (b4:B 0 5) (b8:B 1 5) (b11:B 2 5) (b13:B 3 5) : False:=by
  apply h.fan 5 [0,1,2,3] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b11)
  · exact (h.bs _ _ b13)
theorem f1x18704 (b4:B 0 5) (b8:B 1 5) (b11:B 2 5) (b14:B 4 5) : False:=by
  apply h.fan 5 [0,1,2,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b11)
  · exact (h.bs _ _ b14)
theorem f1x24848 (b4:B 0 5) (b8:B 1 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  apply h.fan 5 [0,1,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b14)
theorem f1x26640 (b4:B 0 5) (b11:B 2 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  apply h.fan 5 [0,2,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b11)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b14)
theorem f1x26880 (b8:B 1 5) (b11:B 2 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  apply h.fan 5 [1,2,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b11)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b14)
end A5.App.FQuadSix
