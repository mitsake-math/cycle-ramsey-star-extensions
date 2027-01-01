import A5AppQuadSixT22
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t44 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b2:B 0 3) (b5:B 1 2) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x102 h b1 b2 b5 b6)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x19017 h r0 r3 r6 r9 r11 r14)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x10246 h b1 b2 b11 b13)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x3106 h b1 b5 b10 b11)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x18001 h r0 r4 r6 r9 r10 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x9993 h r0 r3 r8 r9 r10 r13)
  exact f1x306 h b1 b4 b5 b8
theorem t43 (r0:R 0 1) (r3:R 0 4) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b2:B 0 3) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25129 h r0 r3 r5 r9 r13 r14)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x10246 h b1 b2 b11 b13)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x19017 h r0 r3 r6 r9 r11 r14)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x12356 h b2 b6 b12 b13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x6921 h r0 r3 r8 r9 r11 r12)
  exact f1x340 h b2 b4 b6 b8
theorem t42 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t43 h r0 r3 r5 r9 r14 b1 b2
  · exact t44 h r0 r3 r9 r14 b1 b2 b5
theorem t41 (r0:R 0 1) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t42 h r0 r3 r9 r14 b1 b2
  · exact t45 h r0 r9 r14 b1 b2 b3
theorem t40 (r0:R 0 1) (r2:R 0 3) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b5:B 1 2) (b10:B 2 4) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x3106 h b1 b5 b10 b11)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x19077 h r0 r2 r7 r9 r11 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x170 h b1 b3 b5 b7)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x19017 h r0 r3 r6 r9 r11 r14)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x5216 h b5 b6 b10 b12)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x6921 h r0 r3 r8 r9 r11 r12)
  exact f1x480 h b5 b6 b7 b8
theorem t39 (r0:R 0 1) (r2:R 0 3) (r9:R 2 3) (r10:R 2 4) (r14:R 4 5) (b1:B 0 2) (b5:B 1 2) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x18181 h r0 r2 r8 r9 r10 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x306 h b1 b4 b5 b8)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x18001 h r0 r4 r6 r9 r10 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x480 h b5 b6 b7 b8)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9873 h r0 r4 r7 r9 r10 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x19077 h r0 r2 r7 r9 r11 r14)
  exact f1x10336 h b5 b6 b11 b13
theorem t38 (r0:R 0 1) (r2:R 0 3) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b5:B 1 2) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t39 h r0 r2 r9 r10 r14 b1 b5
  · exact t40 h r0 r2 r9 r14 b1 b5 b10
theorem t37 (r0:R 0 1) (r2:R 0 3) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b10:B 2 4) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x3096 h b3 b4 b10 b11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x22565 h r0 r2 r5 r11 r12 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x19077 h r0 r2 r7 r9 r11 r14)
  exact f1x5256 h b3 b7 b10 b12
theorem t36 (r0:R 0 1) (r2:R 0 3) (r5:R 1 2) (r9:R 2 3) (r10:R 2 4) (r14:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25637 h r0 r2 r5 r10 r13 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x18181 h r0 r2 r8 r9 r10 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x408 h b3 b4 b7 b8)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x19077 h r0 r2 r7 r9 r11 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t35 (r0:R 0 1) (r2:R 0 3) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t36 h r0 r2 r5 r9 r10 r14 b1 b3 b4
  · exact t37 h r0 r2 r5 r9 r14 b1 b3 b4 b10
theorem t34 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b3:B 0 4) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x17076 h r2 r4 r5 r7 r9 r14)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x5256 h b3 b7 b10 b12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25637 h r0 r2 r5 r10 r13 r14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x18001 h r0 r4 r6 r9 r10 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x18181 h r0 r2 r8 r9 r10 r14)
  exact f1x12672 h b7 b8 b12 b13
theorem t33 (r0:R 0 1) (r2:R 0 3) (r5:R 1 2) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t34 h r0 r2 r4 r5 r9 r14 b1 b3
  · exact t35 h r0 r2 r5 r9 r14 b1 b3 b4
end A5.App.FQuadSix
