import A5AppQuadStarT69
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t350 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x655562 h r1 r3 r6 r7 r17 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x919570 h r1 r4 r11 r17 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x442386 h r1 r4 r14 r15 r17 r18)
  exact f1x35136 h b6 b8 b11 b15
theorem t349 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b5:B 0 6) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t350 h r1 r3 r4 r7 r14 r17 r18 r19 b0 b5 b8 b9 b10
  · exact t351 h r3 r4 r7 r14 r17 r18 r19 b0 b1 b5 b8 b9 b10
theorem t348 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x413716 h r2 r4 r12 r14 r17 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x4355 h b0 b1 b8 b12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x442386 h r1 r4 r14 r15 r17 r18)
  exact f1x99072 h b8 b9 b15 b16
theorem t347 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x475146 h r1 r3 r14 r16 r17 r18)
  exact f1x4355 h b0 b1 b8 b12
theorem t346 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x462882 h r1 r5 r12 r16 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x348196 h r2 r5 r12 r14 r16 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x217112 h r3 r4 r12 r14 r16 r17)
  exact f1x330 h b1 b3 b6 b8
theorem t345 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x82160 h r4 r5 r6 r7 r14 r16)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t346 h r4 r5 r7 r12 r14 r16 r17 r18 b0 b6 b8 b9 b10
  · exact t347 h r4 r5 r7 r14 r16 r17 r18 b0 b6 b8 b9 b10 b12
theorem t344 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t345 h r4 r5 r7 r14 r16 r17 r18 b0 b8 b9 b10
  · exact t348 h r4 r5 r7 r14 r17 r18 b0 b8 b9 b10 b16
theorem t343 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t344 h r4 r5 r7 r14 r17 r18 b0 b8 b9 b10
  · exact t349 h r4 r7 r14 r17 r18 b0 b5 b8 b9 b10
theorem t342 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t343 h r4 r7 r14 r17 r18 b0 b8 b9 b10
  · exact t352 h r4 r7 r14 r17 b0 b8 b9 b10 b18
theorem t341 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x147850 h r1 r3 r7 r8 r14 r17)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x10648 h r3 r4 r7 r8 r11 r13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x188440 h r3 r4 r13 r14 r15 r17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x787968 h b9 b10 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x614784 h r7 r8 r13 r14 r16 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12692 h r2 r4 r7 r8 r12 r13)
  exact f1x333824 h b11 b12 b16 b18
theorem t340 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x393648 h r4 r5 r7 r8 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x418176 h r7 r8 r13 r14 r17 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264594 h r1 r4 r7 r8 r11 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x147850 h r1 r3 r7 r8 r14 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x442386 h r1 r4 r14 r15 r17 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x541062 h r1 r2 r7 r8 r14 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x475456 h r6 r8 r14 r16 r17 r18)
  exact f1x66053 h b0 b2 b9 b16
theorem t339 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t340 h r4 r7 r8 r14 r17 r18 b0 b9 b10
  · exact t341 h r4 r7 r8 r14 r17 b0 b9 b10 b18
end A5.App.FQuadStar
