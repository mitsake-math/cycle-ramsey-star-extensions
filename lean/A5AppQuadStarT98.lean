import A5AppQuadStarT97
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t14 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x141857 h r0 r5 r9 r11 r13 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x134674 h r1 r4 r9 r10 r11 r17)
  exact f1x4355 h b0 b1 b8 b12
theorem t13 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t14 h r4 r5 r9 r10 r11 r13 r17 r18 b6 b8 b12
  · exact t15 h r4 r5 r9 r10 r13 r17 r18 b6 b8 b11 b12
theorem t12 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x267810 h r1 r5 r9 r10 r12 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x13864 h r3 r5 r9 r10 r12 r13)
  exact f1x330 h b1 b3 b6 b8
theorem t11 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t12 h r4 r5 r9 r10 r12 r13 r17 r18 b6 b8
  · exact t13 h r4 r5 r9 r10 r13 r17 r18 b6 b8 b12
theorem t10 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t11 h r4 r5 r9 r10 r13 r17 r18 b6 b8
  · exact t16 h r4 r5 r10 r13 r17 r18 b6 b8 b9
theorem t9 (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x271650 h r1 r5 r8 r10 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x394516 h r2 r4 r8 r10 r17 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x393648 h r4 r5 r7 r8 r17 r18)
  exact f1x198 h b1 b2 b6 b7
theorem t8 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t9 h r4 r5 r8 r10 r13 r17 r18 b6
  · exact t10 h r4 r5 r10 r13 r17 r18 b6 b8
theorem t7 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x140372 h r2 r4 r6 r10 r13 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x139504 h r4 r5 r6 r7 r13 r17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x271464 h r3 r5 r6 r10 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x267376 h r4 r5 r6 r10 r12 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x435264 h r6 r10 r13 r15 r17 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x32905 h b0 b3 b7 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x204897 h r0 r5 r6 r13 r16 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x142353 h r0 r4 r10 r11 r13 r17)
  exact f1x6156 h b2 b3 b11 b12
theorem t6 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t7 h r4 r5 r6 r10 r13 r17 r18
  · exact t8 h r4 r5 r10 r13 r17 r18 b6
theorem t5 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t6 h r4 r5 r10 r13 r17 r18
  · exact t21 h r4 r5 r10 r13 r17 b18
theorem t4 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t5 h r4 r5 r10 r13 r17
  · exact t40 h r4 r10 r13 r17 b5
theorem t3 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t4 h r4 r10 r13 r17
  · exact t81 h r4 r10 r13 b17
end A5.App.FQuadStar
