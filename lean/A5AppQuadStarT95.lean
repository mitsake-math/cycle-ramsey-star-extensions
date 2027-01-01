import A5AppQuadStarT94
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t50 (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x25748 h r2 r4 r7 r10 r13 r14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x140372 h r2 r4 r6 r10 r13 r17)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t51 h r2 r4 r9 r10 r13 r14 r17 b0 b5 b6 b7
  · exact t52 h r2 r4 r10 r13 r14 r17 b0 b5 b6 b7 b9
theorem t49 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t50 h r2 r4 r10 r13 r14 r17 b0 b5
  · exact t55 h r4 r10 r13 r14 r17 b0 b2 b5
theorem t48 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x557092 h b2 b5 b15 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x549137 h r0 r4 r8 r13 r14 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  exact f1x6528 h b7 b8 b11 b12
theorem t47 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x427025 h r0 r4 r10 r15 r17 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x188440 h r3 r4 r13 r14 r15 r17)
  exact f1x327692 h b2 b3 b16 b18
theorem t46 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t47 h r0 r4 r10 r13 r14 r15 r17 b2 b5 b7 b11 b16
  · exact t48 h r0 r4 r10 r13 r14 r17 b2 b5 b7 b11 b15 b16
theorem t45 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x213073 h r0 r4 r6 r14 r16 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x205827 h r0 r1 r10 r13 r16 r17)
  exact f1x198 h b1 b2 b6 b7
theorem t44 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t45 h r0 r4 r10 r13 r14 r16 r17 b2 b5 b7 b11
  · exact t46 h r0 r4 r10 r13 r14 r17 b2 b5 b7 b11 b16
theorem t43 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x156165 h r0 r2 r9 r13 r14 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x91141 h r0 r2 r10 r13 r14 r16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x140372 h r2 r4 r6 r10 r13 r17)
  exact f1x68160 h b6 b9 b11 b16
theorem t42 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b5:B 0 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x155793 h r0 r4 r7 r13 r14 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x142353 h r0 r4 r10 r11 r13 r17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t43 h r0 r2 r4 r10 r13 r14 r17 b5 b7 b11
  · exact t44 h r0 r4 r10 r13 r14 r17 b2 b5 b7 b11
theorem t41 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b5:B 0 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t42 h r0 r4 r10 r13 r14 r17 b5
  · exact t49 h r4 r10 r13 r14 r17 b0 b5
theorem t40 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t41 h r4 r10 r13 r14 r17 b5
  · exact t64 h r4 r10 r13 r17 b5 b14
theorem t39 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x328064 h b7 b8 b16 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x139504 h r4 r5 r6 r7 r13 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11440 h r4 r5 r7 r10 r11 r13)
  exact f1x68160 h b6 b9 b11 b16
end A5.App.FQuadStar
