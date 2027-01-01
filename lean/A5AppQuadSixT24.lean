import A5AppQuadSixT23
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t32 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b8:B 1 5) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x10512 h b4 b8 b11 b13)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x17076 h r2 r4 r5 r7 r9 r14)
  exact f1x12672 h b7 b8 b12 b13
theorem t31 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r9:R 2 3) (r11:R 2 5) (r14:R 4 5) (b1:B 0 2) (b8:B 1 5) (b13:B 3 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x22565 h r0 r2 r5 r11 r12 r14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x19017 h r0 r3 r6 r9 r11 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x19077 h r0 r2 r7 r9 r11 r14)
  exact f1x12672 h b7 b8 b12 b13
theorem t30 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25129 h r0 r3 r5 r9 r13 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x17196 h r2 r3 r5 r8 r9 r14)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t31 h r0 r2 r3 r5 r9 r11 r14 b1 b8 b13
  · exact t32 h r0 r2 r3 r5 r9 r14 b1 b8 b11 b13
theorem t29 (r0:R 0 1) (r2:R 0 3) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t30 h r0 r2 r3 r5 r9 r14 b1
  · exact t33 h r0 r2 r5 r9 r14 b1 b3
theorem t28 (r0:R 0 1) (r2:R 0 3) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t29 h r0 r2 r5 r9 r14 b1
  · exact t38 h r0 r2 r9 r14 b1 b5
theorem t27 (r0:R 0 1) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t28 h r0 r2 r9 r14 b1
  · exact t41 h r0 r9 r14 b1 b2
theorem t26 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b12:B 3 4) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x12672 h b7 b8 b12 b13)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x25129 h r0 r3 r5 r9 r13 r14)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x204 h b2 b3 b6 b7)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x25637 h r0 r2 r5 r10 r13 r14)
  exact f1x5256 h b3 b7 b10 b12
theorem t25 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r9:R 2 3) (r12:R 3 4) (r14:R 4 5) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x340 h b2 b4 b6 b8)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x22565 h r0 r2 r5 r11 r12 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x408 h b3 b4 b7 b8)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25129 h r0 r3 r5 r9 r13 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t24 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x480 h b5 b6 b7 b8)
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t25 h r0 r1 r5 r9 r12 r14 b6 b7 b8
  · exact t26 h r0 r1 r5 r9 r14 b6 b7 b8 b12
theorem t23 (r0:R 0 1) (r1:R 0 2) (r8:R 1 5) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) (b7:B 1 4) (b10:B 2 4) (b12:B 3 4) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x5216 h b5 b6 b10 b12)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x5256 h b3 b7 b10 b12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25129 h r0 r3 r5 r9 r13 r14)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x17196 h r2 r3 r5 r8 r9 r14)
  exact f1x12356 h b2 b6 b12 b13
theorem t22 (r0:R 0 1) (r1:R 0 2) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (r14:R 4 5) (b6:B 1 3) (b7:B 1 4) (b12:B 3 4) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x18181 h r0 r2 r8 r9 r10 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x204 h b2 b3 b6 b7)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9993 h r0 r3 r8 r9 r10 r13)
  exact f1x12356 h b2 b6 b12 b13
theorem t21 (r0:R 0 1) (r1:R 0 2) (r8:R 1 5) (r9:R 2 3) (r14:R 4 5) (b6:B 1 3) (b7:B 1 4) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x21251 h r0 r1 r8 r9 r12 r14)
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t22 h r0 r1 r8 r9 r10 r14 b6 b7 b12
  · exact t23 h r0 r1 r8 r9 r14 b6 b7 b10 b12
end A5.App.FQuadSix
