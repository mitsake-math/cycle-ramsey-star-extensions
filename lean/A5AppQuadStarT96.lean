import A5AppQuadStarT95
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t38 (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x266816 h b6 b9 b12 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x140372 h r2 r4 r6 r10 r13 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x139504 h r4 r5 r6 r7 r13 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x532848 h r4 r5 r6 r8 r13 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x66053 h b0 b2 b9 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x142353 h r0 r4 r10 r11 r13 r17)
  exact f1x333824 h b11 b12 b16 b18
theorem t37 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t38 h r4 r5 r8 r10 r13 r17 b9 b16 b18
  · exact t39 h r4 r5 r10 r13 r17 b8 b9 b16 b18
theorem t36 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266816 h b6 b9 b12 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x208936 h r3 r5 r12 r13 r16 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x176176 h r4 r5 r12 r13 r15 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x330 h b1 b3 b6 b8)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x205827 h r0 r1 r10 r13 r16 r17)
  exact f1x262665 h b0 b3 b9 b18
theorem t35 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b9:B 1 5) (b18:B 4 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x204897 h r0 r5 r6 r13 r16 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x197714 h r1 r4 r6 r10 r16 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x74852 h r2 r5 r6 r10 r13 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x139504 h r4 r5 r6 r7 r13 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x68720 h r4 r5 r6 r10 r11 r16)
  exact f1x2179 h b0 b1 b7 b11
theorem t34 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t35 h r4 r5 r6 r10 r13 r16 r17 b9 b18
  · exact t36 h r4 r5 r10 r13 r16 r17 b6 b9 b18
theorem t33 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t34 h r4 r5 r10 r13 r16 r17 b9 b18
  · exact t37 h r4 r5 r10 r13 r17 b9 b16 b18
theorem t32 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x197416 h r3 r5 r8 r9 r16 r17)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4355 h b0 b1 b8 b12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x204897 h r0 r5 r6 r13 r16 r17)
  exact f1x35136 h b6 b8 b11 b15
theorem t31 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x205827 h r0 r1 r10 r13 r16 r17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x197218 h r1 r5 r6 r9 r16 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x139938 h r1 r5 r7 r9 r13 r17)
  exact f1x37056 h b6 b7 b12 b15
theorem t30 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t31 h r1 r4 r5 r9 r10 r13 r16 r17 b11 b12 b15 b18
  · exact t32 h r4 r5 r9 r10 r13 r16 r17 b1 b11 b12 b15 b18
theorem t29 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x99880 h r3 r5 r9 r10 r15 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x164656 h r4 r5 r8 r9 r15 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x140806 h r1 r2 r9 r10 r13 r17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x74852 h r2 r5 r6 r10 r13 r16)
  exact f1x330 h b1 b3 b6 b8
theorem t28 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x333824 h b11 b12 b16 b18)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t29 h r4 r5 r9 r10 r13 r15 r16 r17 b11 b12 b18
  · exact t30 h r4 r5 r9 r10 r13 r16 r17 b11 b12 b15 b18
theorem t27 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x141857 h r0 r5 r9 r11 r13 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x134674 h r1 r4 r9 r10 r11 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x11812 h r2 r5 r9 r10 r11 r13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x133744 h r4 r5 r6 r9 r11 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x11440 h r4 r5 r7 r10 r11 r13)
  exact f1x198 h b1 b2 b6 b7
end A5.App.FQuadStar
