import A5AppFiveStarT28
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t162 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t163 h r0 r4 r5 r7 r12 r15 b1 b11 b13 b17
  · exact t164 h r0 r4 r5 r12 r15 b1 b7 b11 b13 b17
theorem t161 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12561 h r0 r4 r8 r12 r13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x45076 h r2 r4 r12 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x536624 h r4 r5 r12 r13 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x147462 h b1 b2 b14 b17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x25121 h r0 r5 r9 r13 r14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x25617 h r0 r4 r10 r13 r14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x282672 h r4 r5 r12 r14 r18)
  exact f1x787968 h b9 b10 b18 b19
theorem t160 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t161 h r0 r4 r5 r12 r13 r15 b1 b11 b17
  · exact t162 h r0 r4 r5 r12 r15 b1 b11 b13 b17
theorem t159 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1122 h b1 b5 b6 b10)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x164129 h r0 r5 r8 r15 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x426032 h r4 r5 r15 r17 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270656 h b6 b8 b13 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x12809 h r0 r3 r9 r12 r13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x45076 h r2 r4 r12 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x536624 h r4 r5 r12 r13 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t158 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x787968 h b9 b10 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x528481 h r0 r5 r6 r12 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x659648 h r6 r7 r12 r17 r19)
  exact f1x1188 h b2 b5 b7 b10
theorem t157 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b8:B 1 4) (b10:B 1 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x4696 h r3 r4 r6 r9 r12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102976 h r6 r9 r12 r15 r16)
  exact f1x327692 h b2 b3 b16 b18
theorem t156 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b8:B 1 4) (b10:B 1 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t157 h r0 r4 r6 r9 r12 r15 r17 b1 b2 b8 b10 b11 b18
  · exact t158 h r0 r4 r6 r12 r15 r17 b1 b2 b8 b9 b10 b11 b18
theorem t155 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b10:B 1 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x12561 h r0 r4 r8 r12 r13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x98577 h r0 r4 r8 r15 r16)
  exact f1x73734 h b1 b2 b13 b16
theorem t154 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x36933 h r0 r2 r6 r12 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266321 h r0 r4 r6 r12 r18)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t155 h r0 r4 r6 r8 r12 r15 r17 b1 b2 b10 b11 b18
  · exact t156 h r0 r4 r6 r12 r15 r17 b1 b2 b8 b10 b11 b18
theorem t153 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t154 h r0 r4 r6 r12 r15 r17 b1 b10 b11
  · exact t159 h r0 r4 r12 r15 r17 b1 b6 b10 b11
theorem t152 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x164873 h r0 r3 r10 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x197649 h r0 r4 r10 r16 r17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x169024 h r6 r10 r12 r15 r17)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x12561 h r0 r4 r8 r12 r13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x164129 h r0 r5 r8 r15 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x33556 h r2 r4 r8 r9 r15)
  exact f1x68160 h b6 b9 b11 b16
theorem t151 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t152 h r0 r4 r10 r12 r15 r17 b1 b11
  · exact t153 h r0 r4 r12 r15 r17 b1 b10 b11
end A5.App.FFiveStar
