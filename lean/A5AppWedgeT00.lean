import A5AppWedgeC00
namespace A5.App.FWedge
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t26 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x102 h b1 b2 b5 b6)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4229 h b0 b2 b7 b12)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x4649 h r0 r3 r5 r9 r12)
  exact f1x204 h b2 b3 b6 b7
theorem t25 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b14:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x16529 h b0 b4 b7 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x7188 h r2 r4 r10 r11 r12)
  exact f1x20800 h b6 b8 b12 b14
theorem t24 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (r14:R 4 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x25606 h r1 r2 r10 r13 r14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x22534 h r1 r2 r11 r12 r14)
  exact f1x12672 h b7 b8 b12 b13
theorem t23 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  rcases h.co 4 5 (by decide) with r14|b14
  · exact t24 h r0 r1 r2 r9 r10 r11 r14 b0 b1 b6 b7 b8
  · exact t25 h r0 r1 r2 r9 r10 r11 b0 b1 b6 b7 b8 b14
theorem t22 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2307 h b0 b1 b8 b11)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t23 h r0 r1 r2 r9 r10 r11 b0 b1 b6 b7 b8
  · exact t26 h r0 r1 r9 r10 r11 b0 b1 b2 b6 b7 b8
theorem t21 (r0:R 0 1) (r1:R 0 2) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b7:B 1 4) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8963 h r0 r1 r8 r9 r13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17667 h r0 r1 r8 r10 r14)
  exact f1x24768 h b6 b7 b13 b14
theorem t20 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b7:B 1 4) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1155 h b0 b1 b7 b10)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t21 h r0 r1 r8 r9 r10 b0 b1 b6 b7
  · exact t22 h r0 r1 r9 r10 b0 b1 b6 b7 b8
theorem t19 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b8:B 1 5) (b12:B 3 4) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2307 h b0 b1 b8 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18563 h r0 r1 r7 r11 r14)
  exact f1x20800 h b6 b8 b12 b14
theorem t18 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b12:B 3 4) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8963 h r0 r1 r8 r9 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2442 h r1 r3 r7 r8 r11)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1426 h r1 r4 r7 r8 r10)
  exact f1x15360 h b10 b11 b12 b13
theorem t17 (r0:R 0 1) (r1:R 0 2) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4739 h r0 r1 r7 r9 r12)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t18 h r0 r1 r3 r7 r8 r9 b0 b1 b6 b12
  · exact t19 h r0 r1 r3 r7 r9 b0 b1 b6 b8 b12
theorem t16 (r0:R 0 1) (r1:R 0 2) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x579 h b0 b1 b6 b9)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t17 h r0 r1 r7 r9 b0 b1 b6
  · exact t20 h r0 r1 r9 b0 b1 b6 b7
theorem t15 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b10:B 2 4) (b11:B 2 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x1065 h b0 b3 b5 b10)
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x18442 h b1 b3 b11 b14)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x16562 h r1 r4 r5 r7 r14)
  exact f1x3096 h b3 b4 b10 b11
end A5.App.FWedge
