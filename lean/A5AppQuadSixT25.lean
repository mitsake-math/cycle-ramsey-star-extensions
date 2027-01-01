import A5AppQuadSixT24
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t20 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) (b7:B 1 4) : False:=by
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t21 h r0 r1 r8 r9 r14 b6 b7
  · exact t24 h r0 r1 r9 r14 b6 b7 b8
theorem t19 (r0:R 0 1) (r1:R 0 2) (r7:R 1 4) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x12356 h b2 b6 b12 b13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x19077 h r0 r2 r7 r9 r11 r14)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x10336 h b5 b6 b11 b13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x17076 h r2 r4 r5 r7 r9 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x17196 h r2 r3 r5 r8 r9 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t18 (r0:R 0 1) (r1:R 0 2) (r7:R 1 4) (r9:R 2 3) (r12:R 3 4) (r14:R 4 5) (b4:B 0 5) (b6:B 1 3) (b8:B 1 5) (b13:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x340 h b2 b4 b6 b8)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x19077 h r0 r2 r7 r9 r11 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t17 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r7:R 1 4) (r9:R 2 3) (r12:R 3 4) (r14:R 4 5) (b6:B 1 3) (b8:B 1 5) (b13:B 3 5) : False:=by
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6801 h r0 r4 r7 r9 r11 r12)
  exact f1x10336 h b5 b6 b11 b13
theorem t16 (r0:R 0 1) (r1:R 0 2) (r7:R 1 4) (r9:R 2 3) (r12:R 3 4) (r14:R 4 5) (b6:B 1 3) (b13:B 3 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x21251 h r0 r1 r8 r9 r12 r14)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t17 h r0 r1 r4 r7 r9 r12 r14 b6 b8 b13
  · exact t18 h r0 r1 r7 r9 r12 r14 b4 b6 b8 b13
theorem t15 (r0:R 0 1) (r1:R 0 2) (r7:R 1 4) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25219 h r0 r1 r7 r9 r13 r14)
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t16 h r0 r1 r7 r9 r12 r14 b6 b13
  · exact t19 h r0 r1 r7 r9 r14 b6 b12 b13
theorem t14 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) : False:=by
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t15 h r0 r1 r7 r9 r14 b6
  · exact t20 h r0 r1 r9 r14 b6 b7
theorem t13 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b3:B 0 4) (b4:B 0 5) (b12:B 3 4) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x25667 h r0 r1 r6 r10 r13 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x25219 h r0 r1 r7 r9 r13 r14)
  exact f1x5256 h b3 b7 b10 b12
theorem t12 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r12:R 3 4) (r14:R 4 5) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x22595 h r0 r1 r6 r11 r12 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x21251 h r0 r1 r8 r9 r12 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x408 h b3 b4 b7 b8)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25219 h r0 r1 r7 r9 r13 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t11 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t12 h r0 r1 r6 r9 r12 r14 b3 b4
  · exact t13 h r0 r1 r6 r9 r14 b3 b4 b12
theorem t10 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b3:B 0 4) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x18001 h r0 r4 r6 r9 r10 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x17106 h r1 r4 r6 r7 r9 r14)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x5256 h b3 b7 b10 b12)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x22595 h r0 r1 r6 r11 r12 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x21251 h r0 r1 r8 r9 r12 r14)
  exact f1x3456 h b7 b8 b10 b11
theorem t9 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b3:B 0 4) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t10 h r0 r1 r4 r6 r9 r14 b3
  · exact t11 h r0 r1 r6 r9 r14 b3 b4
end A5.App.FQuadSix
