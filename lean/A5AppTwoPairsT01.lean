import A5AppTwoPairsT00
namespace A5.App.FTwoPairs
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t26 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b9:B 2 3) (b12:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18956 h r2 r3 r9 r11 r14)
  exact f1x20800 h b6 b8 b12 b14
theorem t25 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b9:B 2 3) : False:=by
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x5157 h r0 r2 r5 r10 r12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x22534 h r1 r2 r11 r12 r14)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x7188 h r2 r4 r10 r11 r12)
  exact f1x16529 h b0 b4 b7 b14
theorem t24 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b9:B 2 3) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t25 h r0 r1 r2 r9 r10 r11 r12 b0 b6 b7 b8 b9
  · exact t26 h r0 r1 r2 r9 r10 r11 b0 b6 b7 b8 b9 b12
theorem t23 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r10:R 2 4) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b9:B 2 3) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2880 h b6 b8 b9 b11)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t24 h r0 r1 r2 r9 r10 r11 b0 b6 b7 b8 b9
  · exact t27 h r0 r1 r9 r10 r11 b0 b2 b6 b7 b8 b9
theorem t22 (r0:R 0 1) (r1:R 0 2) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b9:B 2 3) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8963 h r0 r1 r8 r9 r13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17667 h r0 r1 r8 r10 r14)
  exact f1x24768 h b6 b7 b13 b14
theorem t21 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b9:B 2 3) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1728 h b6 b7 b9 b10)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t22 h r0 r1 r8 r9 r10 b0 b6 b7 b9
  · exact t23 h r0 r1 r9 r10 b0 b6 b7 b8 b9
theorem t20 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b6:B 1 3) (b8:B 1 5) (b9:B 2 3) (b12:B 3 4) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2880 h b6 b8 b9 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18563 h r0 r1 r7 r11 r14)
  exact f1x20800 h b6 b8 b12 b14
theorem t19 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b6:B 1 3) (b9:B 2 3) (b12:B 3 4) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8963 h r0 r1 r8 r9 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2442 h r1 r3 r7 r8 r11)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1426 h r1 r4 r7 r8 r10)
  exact f1x15360 h b10 b11 b12 b13
theorem t18 (r0:R 0 1) (r1:R 0 2) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b6:B 1 3) (b9:B 2 3) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4739 h r0 r1 r7 r9 r12)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t19 h r0 r1 r3 r7 r8 r9 b0 b6 b9 b12
  · exact t20 h r0 r1 r3 r7 r9 b0 b6 b8 b9 b12
theorem t17 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (b0:B 0 1) (b6:B 1 3) (b9:B 2 3) : False:=by
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t18 h r0 r1 r7 r9 b0 b6 b9
  · exact t21 h r0 r1 r9 b0 b6 b7 b9
theorem t16 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (b0:B 0 1) (b3:B 0 4) (b9:B 2 3) (b14:B 4 5) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x16649 h b0 b3 b8 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8963 h r0 r1 r8 r9 r13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x850 h r1 r4 r6 r8 r9)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x16529 h b0 b4 b7 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4739 h r0 r1 r7 r9 r12)
  exact f1x12312 h b3 b4 b12 b13
theorem t15 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (b0:B 0 1) (b9:B 2 3) (b14:B 4 5) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1609 h r0 r3 r6 r9 r10)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x714 h r1 r3 r6 r7 r9)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x16529 h b0 b4 b7 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2641 h r0 r4 r6 r9 r11)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x850 h r1 r4 r6 r8 r9)
  exact f1x3456 h b7 b8 b10 b11
end A5.App.FTwoPairs
