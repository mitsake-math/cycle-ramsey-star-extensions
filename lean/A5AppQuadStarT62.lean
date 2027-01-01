import A5AppQuadStarT61
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t446 (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x442386 h r1 r4 r14 r15 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x442944 h r6 r9 r14 r15 r17 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x313392 h r4 r5 r11 r14 r15 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x413716 h r2 r4 r12 r14 r17 r18)
  exact f1x1188 h b2 b5 b7 b10
theorem t445 (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t446 h r4 r6 r14 r15 r17 r18 b0 b7 b8 b10
  · exact t447 h r4 r6 r14 r15 r17 b0 b7 b8 b10 b18
theorem t444 (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t445 h r4 r6 r14 r15 r17 b0 b7 b8 b10
  · exact t450 h r4 r6 r14 r15 b0 b7 b8 b10 b17
theorem t443 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x655744 h b7 b8 b17 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x573509 h r0 r2 r6 r14 r15 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x802897 h r0 r4 r6 r14 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x541272 h r3 r4 r6 r9 r14 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x6528 h b7 b8 b11 b12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102481 h r0 r4 r6 r12 r15 r16)
  exact f1x328064 h b7 b8 b16 b18
theorem t442 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x180297 h r0 r3 r6 r14 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x213073 h r0 r4 r6 r14 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573509 h r0 r2 r6 r14 r15 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x148052 h r2 r4 r6 r9 r14 r17)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x168033 h r0 r5 r6 r12 r15 r17)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297041 h r0 r4 r6 r11 r15 r18)
  exact f1x328064 h b7 b8 b16 b18
theorem t441 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t442 h r0 r4 r6 r14 r15 r17 b7 b8 b10
  · exact t443 h r0 r4 r6 r14 r15 b7 b8 b10 b17
theorem t440 (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t441 h r0 r4 r6 r14 r15 b7 b8 b10
  · exact t444 h r4 r6 r14 r15 b0 b7 b8 b10
theorem t439 (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t440 h r4 r6 r14 r15 b7 b8 b10
  · exact t453 h r4 r14 r15 b6 b7 b8 b10
theorem t438 (r4:R 0 5) (r14:R 2 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t439 h r4 r14 r15 b7 b8 b10
  · exact t460 h r4 r14 b7 b8 b10 b15
theorem t437 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x787968 h b9 b10 b18 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x25384 h r3 r5 r8 r9 r13 r14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x21296 h r4 r5 r8 r9 r12 r14)
  exact f1x661504 h b11 b12 b17 b19
theorem t436 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x549137 h r0 r4 r8 r13 r14 r19)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x10880 h b7 b9 b11 b13)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x541458 h r1 r4 r8 r9 r14 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x541272 h r3 r4 r6 r9 r14 r19)
  exact f1x270346 h b1 b3 b13 b18
theorem t435 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r14:R 2 6) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x278896 h r4 r5 r6 r8 r14 r18)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t436 h r0 r4 r5 r6 r8 r14 r19 b2 b7 b10 b11 b17 b18
  · exact t437 h r0 r4 r5 r6 r8 r14 b2 b7 b10 b11 b17 b18 b19
end A5.App.FQuadStar
