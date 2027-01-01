import A5AppTwoPairsT01
namespace A5.App.FTwoPairs
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t14 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (b0:B 0 1) (b9:B 2 3) (b14:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t15 h r0 r1 r3 r6 r9 b0 b9 b14
  · exact t16 h r0 r1 r6 r9 b0 b3 b9 b14
theorem t13 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b9:B 2 3) (b10:B 2 4) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x1065 h b0 b3 b5 b10)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1548 h b2 b3 b9 b10)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x3096 h b3 b4 b10 b11)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10277 h r0 r2 r5 r11 r13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x2821 h r0 r2 r8 r9 r11)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x18563 h r0 r1 r7 r11 r14)
  exact f1x408 h b3 b4 b7 b8
theorem t12 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r10:R 2 4) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b9:B 2 3) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5187 h r0 r1 r6 r10 r12)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x17667 h r0 r1 r8 r10 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x408 h b3 b4 b7 b8)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1669 h r0 r2 r7 r9 r10)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x18563 h r0 r1 r7 r11 r14)
  exact f1x2580 h b2 b4 b9 b11
theorem t11 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b9:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t12 h r0 r1 r6 r9 r10 r14 b0 b3 b4 b9
  · exact t13 h r0 r1 r6 r9 r14 b0 b3 b4 b9 b10
theorem t10 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b5:B 1 2) (b8:B 1 5) (b9:B 2 3) (b11:B 2 5) (b12:B 3 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x549 h b0 b2 b5 b9)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x16596 h r2 r4 r6 r7 r14)
  exact f1x4768 h b5 b7 b9 b12
theorem t9 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b8:B 1 5) (b9:B 2 3) (b11:B 2 5) (b12:B 3 4) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8753 h r0 r4 r5 r9 r13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x17457 h r0 r4 r5 r10 r14)
  exact f1x15360 h b10 b11 b12 b13
theorem t8 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b9:B 2 3) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2641 h r0 r4 r6 r9 r11)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x850 h r1 r4 r6 r8 r9)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x20561 h r0 r4 r6 r12 r14)
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t9 h r0 r1 r4 r5 r6 r9 r14 b0 b3 b8 b9 b11 b12
  · exact t10 h r0 r1 r4 r6 r9 r14 b0 b3 b5 b8 b9 b11 b12
theorem t7 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b9:B 2 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t8 h r0 r1 r4 r6 r9 r14 b0 b3 b9
  · exact t11 h r0 r1 r6 r9 r14 b0 b3 b4 b9
theorem t6 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b7:B 1 4) (b9:B 2 3) (b10:B 2 4) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x4229 h b0 b2 b7 b12)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x16716 h r2 r3 r6 r8 r14)
  exact f1x12672 h b7 b8 b12 b13
theorem t5 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (r12:R 3 4) (r14:R 4 5) (b0:B 0 1) (b7:B 1 4) (b9:B 2 3) (b10:B 2 4) (b13:B 3 5) : False:=by
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x4649 h r0 r3 r5 r9 r12)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x20561 h r0 r4 r6 r12 r14)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x549 h b0 b2 b5 b9)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x20741 h r0 r2 r8 r12 r14)
  exact f1x8992 h b5 b8 b9 b13
theorem t4 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b9:B 2 3) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1609 h r0 r3 r6 r9 r10)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x714 h r1 r3 r6 r7 r9)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x24649 h r0 r3 r6 r13 r14)
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t5 h r0 r1 r3 r6 r9 r12 r14 b0 b7 b9 b10 b13
  · exact t6 h r0 r1 r3 r6 r9 r14 b0 b7 b9 b10 b12 b13
theorem t3 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b0:B 0 1) (b9:B 2 3) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t4 h r0 r1 r3 r6 r9 r14 b0 b9
  · exact t7 h r0 r1 r6 r9 r14 b0 b3 b9
end A5.App.FTwoPairs
