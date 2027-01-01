import A5AppWedgeT00
namespace A5.App.FWedge
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t14 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (b0:B 0 1) (b1:B 0 2) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8722 h b1 b4 b9 b13)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4440 h r3 r4 r6 r8 r12)
  exact f1x15360 h b10 b11 b12 b13
theorem t13 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (r13:R 3 5) (b0:B 0 1) (b1:B 0 2) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x24649 h r0 r3 r6 r13 r14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x12553 h r0 r3 r8 r12 r13)
  exact f1x23040 h b9 b11 b12 b14
theorem t12 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (b0:B 0 1) (b1:B 0 2) (b10:B 2 4) (b11:B 2 5) : False:=by
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x714 h r1 r3 r6 r7 r9)
  rcases h.co 3 5 (by decide) with r13|b13
  · exact t13 h r0 r1 r3 r6 r7 r8 r13 b0 b1 b9 b10 b11
  · exact t14 h r0 r1 r3 r6 r7 r8 b0 b1 b9 b10 b11 b13
theorem t11 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r7:R 1 4) (b0:B 0 1) (b1:B 0 2) (b10:B 2 4) (b11:B 2 5) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t12 h r0 r1 r3 r6 r7 r8 b0 b1 b10 b11
  · exact t15 h r0 r1 r6 r7 r8 b0 b1 b3 b10 b11
theorem t10 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r7:R 1 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b10:B 2 4) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10307 h r0 r1 r6 r11 r13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18563 h r0 r1 r7 r11 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x17426 h b1 b4 b10 b14)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x2641 h r0 r4 r6 r9 r11)
  exact f1x26112 h b9 b10 b13 b14
theorem t9 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (b0:B 0 1) (b1:B 0 2) (b10:B 2 4) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x1155 h b0 b1 b7 b10)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t10 h r0 r1 r6 r7 r11 b0 b1 b10
  · exact t11 h r0 r1 r6 r7 b0 b1 b10 b11
theorem t8 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 4) (b8:B 1 5) (b12:B 3 4) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2307 h b0 b1 b8 b11)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10307 h r0 r1 r6 r11 r13)
  exact f1x12672 h b7 b8 b12 b13
theorem t7 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r8:R 1 5) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 4) (b12:B 3 4) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2374 h r1 r2 r6 r8 r11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17667 h r0 r1 r8 r10 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x16529 h b0 b4 b7 b14)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x850 h r1 r4 r6 r8 r9)
  exact f1x23040 h b9 b11 b12 b14
theorem t6 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 4) (b12:B 3 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x4229 h b0 b2 b7 b12)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t7 h r0 r1 r2 r6 r8 r10 b0 b1 b7 b12
  · exact t8 h r0 r1 r2 r6 r10 b0 b1 b7 b8 b12
theorem t5 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r7:R 1 4) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 5) (b12:B 3 4) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17667 h r0 r1 r8 r10 r14)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1426 h r1 r4 r7 r8 r10)
  exact f1x20500 h b2 b4 b12 b14
theorem t4 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r7:R 1 4) (r10:R 2 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b12:B 3 4) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10307 h r0 r1 r6 r11 r13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x3217 h r0 r4 r7 r10 r11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18563 h r0 r1 r7 r11 r14)
  exact f1x20500 h b2 b4 b12 b14
theorem t3 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r7:R 1 4) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b12:B 3 4) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1222 h r1 r2 r6 r7 r10)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t4 h r0 r1 r6 r7 r10 r11 b0 b1 b2 b12
  · exact t5 h r0 r1 r6 r7 r10 b0 b1 b2 b11 b12
end A5.App.FWedge
