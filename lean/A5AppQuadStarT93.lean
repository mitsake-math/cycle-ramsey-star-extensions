import A5AppQuadStarT92
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t74 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x140372 h r2 r4 r6 r10 r13 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x394516 h r2 r4 r8 r10 r17 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x16481 h b0 b5 b6 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x142353 h r0 r4 r10 r11 r13 r17)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t75 h r0 r2 r4 r8 r10 r12 r13 r15 r17 b5 b6 b11 b14 b18 b19
  · exact t76 h r0 r2 r4 r8 r10 r13 r15 r17 b5 b6 b11 b12 b14 b18 b19
theorem t73 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t74 h r2 r4 r8 r10 r13 r17 b5 b14 b19
  · exact t77 h r4 r8 r10 r13 r17 b2 b5 b14 b19
theorem t72 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t73 h r4 r8 r10 r13 r17 b5 b14 b19
  · exact t80 h r4 r10 r13 r17 b5 b8 b14 b19
theorem t71 (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b9:B 1 5) (b14:B 2 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x197714 h r1 r4 r6 r10 r16 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x855104 h r6 r10 r11 r16 r18 r19)
  exact f1x262665 h b0 b3 b9 b18
theorem t70 (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x134674 h r1 r4 r9 r10 r11 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x920128 h r6 r9 r11 r17 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x725568 h r6 r9 r12 r16 r17 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t69 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x140372 h r2 r4 r6 r10 r13 r17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t70 h r4 r6 r9 r10 r11 r12 r13 r17 r19 b0 b2 b3 b5 b14
  · exact t71 h r4 r6 r10 r11 r12 r13 r17 r19 b0 b2 b3 b5 b9 b14
theorem t68 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x205827 h r0 r1 r10 r13 r16 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x721169 h r0 r4 r8 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x459785 h r0 r3 r10 r16 r17 r18)
  exact f1x266816 h b6 b9 b12 b18
theorem t67 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x140806 h r1 r2 r9 r10 r13 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x721417 h r0 r3 r9 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x918021 h r0 r2 r9 r17 r18 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t66 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x142353 h r0 r4 r10 r11 r13 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x140372 h r2 r4 r6 r10 r13 r17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x20520 h b3 b5 b12 b14)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t67 h r0 r2 r3 r4 r9 r10 r13 r17 r19 b5 b6 b11 b12 b14
  · exact t68 h r0 r2 r3 r4 r10 r13 r17 r19 b5 b6 b9 b11 b12 b14
theorem t65 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b14:B 2 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t66 h r0 r4 r10 r13 r17 r19 b5 b14
  · exact t69 h r4 r10 r13 r17 r19 b0 b5 b14
theorem t64 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b5:B 0 6) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t65 h r4 r10 r13 r17 r19 b5 b14
  · exact t72 h r4 r10 r13 r17 b5 b14 b19
theorem t63 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x177664 h r9 r10 r12 r13 r15 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x197714 h r1 r4 r6 r10 r16 r17)
  exact f1x4355 h b0 b1 b8 b12
end A5.App.FQuadStar
