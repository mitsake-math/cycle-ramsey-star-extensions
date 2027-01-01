import A5AppQuadSevenC08
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem f1x575488 (b11:B 2 3) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=h.nb 2 3 4 6 (by decide) b11 b15 b19 (h.bs _ _ b14)
theorem f1x333824 (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) (b18:B 4 5) : False:=h.nb 2 3 5 4 (by decide) b11 b16 (h.bs _ _ b18) (h.bs _ _ b12)
theorem f1x1132544 (b11:B 2 3) (b14:B 2 6) (b16:B 3 5) (b20:B 5 6) : False:=h.nb 2 3 5 6 (by decide) b11 b16 b20 (h.bs _ _ b14)
theorem f1x661504 (b11:B 2 3) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=h.nb 2 3 6 4 (by decide) b11 b17 (h.bs _ _ b19) (h.bs _ _ b12)
theorem f1x1189888 (b11:B 2 3) (b13:B 2 5) (b17:B 3 6) (b20:B 5 6) : False:=h.nb 2 3 6 5 (by decide) b11 b17 (h.bs _ _ b20) (h.bs _ _ b13)
theorem f1x110592 (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=h.nb 2 4 3 5 (by decide) b12 (h.bs _ _ b15) b16 (h.bs _ _ b13)
theorem f1x184320 (b12:B 2 4) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=h.nb 2 4 3 6 (by decide) b12 (h.bs _ _ b15) b17 (h.bs _ _ b14)
theorem f1x1331200 (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) (b20:B 5 6) : False:=h.nb 2 4 5 6 (by decide) b12 b18 b20 (h.bs _ _ b14)
theorem f1x1585152 (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) (b20:B 5 6) : False:=h.nb 2 4 6 5 (by decide) b12 b19 (h.bs _ _ b20) (h.bs _ _ b13)
theorem f1x221184 (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) (b17:B 3 6) : False:=h.nb 2 5 3 6 (by decide) b13 (h.bs _ _ b16) b17 (h.bs _ _ b14)
theorem f1x811008 (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=h.nb 2 5 4 6 (by decide) b13 (h.bs _ _ b18) b19 (h.bs _ _ b14)
theorem f1x1474560 (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=h.nb 3 4 5 6 (by decide) b15 b18 b20 (h.bs _ _ b17)
theorem f1x1671168 (b15:B 3 4) (b16:B 3 5) (b19:B 4 6) (b20:B 5 6) : False:=h.nb 3 4 6 5 (by decide) b15 b19 (h.bs _ _ b20) (h.bs _ _ b16)
theorem f1x983040 (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) : False:=h.nb 3 5 4 6 (by decide) b16 (h.bs _ _ b18) b19 (h.bs _ _ b17)
theorem f1x31 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  apply h.fan 0 [1,2,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
theorem f1x47 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  apply h.fan 0 [1,2,3,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b5
theorem f1x55 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  apply h.fan 0 [1,2,3,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b4
  · exact b5
theorem f1x59 (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  apply h.fan 0 [1,2,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b3
  · exact b4
  · exact b5
theorem f1x61 (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  apply h.fan 0 [1,3,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b2
  · exact b3
  · exact b4
  · exact b5
theorem f1x62 (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  apply h.fan 0 [2,3,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
theorem f1x961 (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  apply h.fan 1 [0,2,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b6
  · exact b7
  · exact b8
  · exact b9
theorem f1x1473 (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  apply h.fan 1 [0,2,3,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b6
  · exact b7
  · exact b8
  · exact b10
theorem f1x1729 (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  apply h.fan 1 [0,2,3,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b6
  · exact b7
  · exact b9
  · exact b10
theorem f1x1857 (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  apply h.fan 1 [0,2,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b6
  · exact b8
  · exact b9
  · exact b10
theorem f1x1921 (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  apply h.fan 1 [0,3,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b0)
  · exact b7
  · exact b8
  · exact b9
  · exact b10
theorem f1x1984 (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  apply h.fan 1 [2,3,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
theorem f1x14402 (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  apply h.fan 2 [0,1,3,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact (h.bs _ _ b6)
  · exact b11
  · exact b12
  · exact b13
theorem f1x22594 (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  apply h.fan 2 [0,1,3,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact (h.bs _ _ b6)
  · exact b11
  · exact b12
  · exact b14
theorem f1x26690 (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  apply h.fan 2 [0,1,3,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact (h.bs _ _ b6)
  · exact b11
  · exact b13
  · exact b14
theorem f1x28738 (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  apply h.fan 2 [0,1,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact (h.bs _ _ b6)
  · exact b12
  · exact b13
  · exact b14
theorem f1x30722 (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  apply h.fan 2 [0,3,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b1)
  · exact b11
  · exact b12
  · exact b13
  · exact b14
theorem f1x30784 (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  apply h.fan 2 [1,3,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b6)
  · exact b11
  · exact b12
  · exact b13
  · exact b14
theorem f1x100484 (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  apply h.fan 3 [0,1,2,4,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b11)
  · exact b15
  · exact b16
theorem f1x166020 (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  apply h.fan 3 [0,1,2,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b11)
  · exact b15
  · exact b17
theorem f1x198788 (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  apply h.fan 3 [0,1,2,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b11)
  · exact b16
  · exact b17
theorem f1x229508 (b2:B 0 3) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  apply h.fan 3 [0,1,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b7)
  · exact b15
  · exact b16
  · exact b17
theorem f1x231428 (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  apply h.fan 3 [0,2,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b2)
  · exact (h.bs _ _ b11)
  · exact b15
  · exact b16
  · exact b17
theorem f1x231552 (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  apply h.fan 3 [1,2,4,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b7)
  · exact (h.bs _ _ b11)
  · exact b15
  · exact b16
  · exact b17
theorem f1x299272 (b3:B 0 4) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  apply h.fan 4 [0,1,2,3,5] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b12)
  · exact (h.bs _ _ b15)
  · exact b18
theorem f1x561416 (b3:B 0 4) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  apply h.fan 4 [0,1,2,3,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b12)
  · exact (h.bs _ _ b15)
  · exact b19
theorem f1x790792 (b3:B 0 4) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  apply h.fan 4 [0,1,2,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b12)
  · exact b18
  · exact b19
theorem f1x819464 (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  apply h.fan 4 [0,1,3,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b15)
  · exact b18
  · exact b19
theorem f1x823304 (b3:B 0 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  apply h.fan 4 [0,2,3,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b3)
  · exact (h.bs _ _ b12)
  · exact (h.bs _ _ b15)
  · exact b18
  · exact b19
theorem f1x823552 (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  apply h.fan 4 [1,2,3,5,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b8)
  · exact (h.bs _ _ b12)
  · exact (h.bs _ _ b15)
  · exact b18
  · exact b19
theorem f1x336400 (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  apply h.fan 5 [0,1,2,3,4] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b9)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b16)
  · exact (h.bs _ _ b18)
theorem f1x1122832 (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  apply h.fan 5 [0,1,2,3,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b9)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b16)
  · exact b20
theorem f1x1319440 (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  apply h.fan 5 [0,1,2,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b9)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b18)
  · exact b20
theorem f1x1376784 (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  apply h.fan 5 [0,1,3,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b9)
  · exact (h.bs _ _ b16)
  · exact (h.bs _ _ b18)
  · exact b20
theorem f1x1384464 (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  apply h.fan 5 [0,2,3,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b4)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b16)
  · exact (h.bs _ _ b18)
  · exact b20
theorem f1x1384960 (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  apply h.fan 5 [1,2,3,4,6] (by decide) rfl
  intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact (h.bs _ _ b9)
  · exact (h.bs _ _ b13)
  · exact (h.bs _ _ b16)
  · exact (h.bs _ _ b18)
  · exact b20
end A5.App.FQuadSeven
