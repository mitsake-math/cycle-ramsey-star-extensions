import A5AppQuadStarT93
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t62 (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x210176 h r8 r10 r12 r13 r16 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x124160 h r8 r10 r13 r14 r15 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x197714 h r1 r4 r6 r10 r16 r17)
  exact f1x36870 h b1 b2 b12 b15
theorem t61 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x327692 h b2 b3 b16 b18)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t62 h r4 r8 r9 r10 r13 r14 r16 r17 b0 b2 b3 b5 b18
  · exact t63 h r4 r9 r10 r13 r14 r16 r17 b0 b2 b3 b5 b8 b18
theorem t60 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b8:B 1 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x442386 h r1 r4 r14 r15 r17 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x435264 h r6 r10 r13 r15 r17 r18)
  exact f1x330 h b1 b3 b6 b8
theorem t59 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x279826 h r1 r4 r8 r10 r14 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x418176 h r7 r8 r13 r14 r17 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x404736 h r8 r10 r11 r13 r17 r18)
  exact f1x2179 h b0 b1 b7 b11
theorem t58 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t59 h r4 r8 r10 r13 r14 r17 r18 b0 b2 b3 b5
  · exact t60 h r4 r10 r13 r14 r17 r18 b0 b2 b3 b5 b8
theorem t57 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t58 h r4 r10 r13 r14 r17 r18 b0 b2 b3 b5
  · exact t61 h r4 r10 r13 r14 r17 b0 b2 b3 b5 b18
theorem t56 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x188440 h r3 r4 r13 r14 r15 r17)
  exact f1x33029 h b0 b2 b8 b15
theorem t55 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t56 h r3 r4 r10 r13 r14 r17 b0 b2 b5
  · exact t57 h r4 r10 r13 r14 r17 b0 b2 b3 b5
theorem t54 (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x581652 h r2 r4 r13 r14 r15 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x667668 h r2 r4 r12 r13 r17 r19)
  exact f1x37056 h b6 b7 b12 b15
theorem t53 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x394516 h r2 r4 r8 r10 r17 r18)
  exact f1x262665 h b0 b3 b9 b18
theorem t52 (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t53 h r2 r4 r8 r10 r13 r14 r17 b0 b5 b6 b7 b9
  · exact t54 h r2 r4 r10 r13 r14 r17 b0 b5 b6 b7 b8 b9
theorem t51 (r2:R 0 3) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x140806 h r1 r2 r9 r10 r13 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x19988 h r2 r4 r9 r10 r11 r14)
  exact f1x2179 h b0 b1 b7 b11
end A5.App.FQuadStar
