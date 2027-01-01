import A5AppQuadStarT96
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t26 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b12:B 2 4) (b18:B 4 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t27 h r4 r5 r9 r10 r11 r13 r17 b12 b18
  · exact t28 h r4 r5 r9 r10 r13 r17 b11 b12 b18
theorem t25 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x33029 h b0 b2 b8 b15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x141857 h r0 r5 r9 r11 r13 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x537121 h r0 r5 r9 r12 r13 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x396 h b2 b3 b7 b8)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x155793 h r0 r4 r7 r13 r14 r17)
  exact f1x575488 h b11 b14 b15 b19
theorem t24 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x140806 h r1 r2 r9 r10 r13 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11812 h r2 r5 r9 r10 r11 r13)
  exact f1x34826 h b1 b3 b11 b15
theorem t23 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x13864 h r3 r5 r9 r10 r12 r13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x176176 h r4 r5 r12 r13 r15 r17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t24 h r2 r4 r5 r9 r10 r12 r13 r17 b3 b8 b15 b18
  · exact t25 h r4 r5 r9 r10 r12 r13 r17 b2 b3 b8 b15 b18
theorem t22 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t23 h r4 r5 r9 r10 r12 r13 r17 b18
  · exact t26 h r4 r5 r9 r10 r13 r17 b12 b18
theorem t21 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b18:B 4 5) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t22 h r4 r5 r9 r10 r13 r17 b18
  · exact t33 h r4 r5 r10 r13 r17 b9 b18
theorem t20 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x35136 h b6 b8 b11 b15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x296112 h r4 r5 r7 r10 r15 r18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x434210 h r1 r5 r13 r15 r17 r18)
  exact f1x2179 h b0 b1 b7 b11
theorem t19 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x11440 h r4 r5 r7 r10 r11 r13)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x403496 h r3 r5 r11 r13 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x399408 h r4 r5 r11 r12 r17 r18)
  exact f1x4169 h b0 b3 b6 b12
theorem t18 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t19 h r4 r5 r10 r11 r13 r17 r18 b0 b6 b8 b9
  · exact t20 h r4 r5 r10 r13 r17 r18 b0 b6 b8 b9 b11
theorem t17 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x142353 h r0 r4 r10 r11 r13 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x427025 h r0 r4 r10 r15 r17 r18)
  exact f1x35136 h b6 b8 b11 b15
theorem t16 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t17 h r0 r4 r5 r10 r13 r17 r18 b6 b8 b9
  · exact t18 h r4 r5 r10 r13 r17 r18 b0 b6 b8 b9
theorem t15 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x35136 h b6 b8 b11 b15)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x426529 h r0 r5 r9 r15 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x296484 h r2 r5 r9 r10 r15 r18)
  exact f1x2117 h b0 b2 b6 b11
end A5.App.FQuadStar
