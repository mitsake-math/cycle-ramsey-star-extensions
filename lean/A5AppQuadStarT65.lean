import A5AppQuadStarT64
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t410 (r4:R 0 5) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x529472 h b6 b10 b12 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x413716 h r2 r4 r12 r14 r17 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x442386 h r1 r4 r14 r15 r17 r18)
  exact f1x558208 h b7 b10 b15 b19
theorem t409 (r4:R 0 5) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x919570 h r1 r4 r11 r17 r18 r19)
  exact f1x198 h b1 b2 b6 b7
theorem t408 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x925702 h r1 r2 r13 r17 r18 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x804884 h r2 r4 r11 r14 r18 r19)
  exact f1x2179 h b0 b1 b7 b11
theorem t407 (r4:R 0 5) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x549137 h r0 r4 r8 r13 r14 r19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t408 h r2 r4 r8 r13 r14 r17 r18 r19 b0 b6 b7 b9 b10
  · exact t409 h r4 r8 r13 r14 r17 r18 r19 b0 b2 b6 b7 b9 b10
theorem t406 (r4:R 0 5) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t407 h r4 r8 r13 r14 r17 r18 r19 b6 b7 b9 b10
  · exact t410 h r4 r8 r13 r14 r17 r18 b6 b7 b9 b10 b19
theorem t405 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t406 h r4 r8 r13 r14 r17 r18 b6 b7 b9 b10
  · exact t411 h r4 r8 r14 r17 r18 b6 b7 b9 b10 b13
theorem t404 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t405 h r4 r8 r14 r17 r18 b6 b7 b9 b10
  · exact t414 h r4 r8 r14 r17 b6 b7 b9 b10 b18
theorem t403 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x147788 h r2 r3 r6 r8 r14 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x188440 h r3 r4 r13 r14 r15 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x98642 h r1 r4 r6 r8 r15 r16)
  exact f1x66053 h b0 b2 b9 b16
theorem t402 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r19:R 4 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x180297 h r0 r3 r6 r14 r15 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x573509 h r0 r2 r6 r14 r15 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x180483 h r0 r1 r8 r14 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x213073 h r0 r4 r6 r14 r16 r17)
  exact f1x327692 h b2 b3 b16 b18
theorem t401 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x295552 h b7 b9 b15 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x787968 h b9 b10 b18 b19)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t402 h r0 r4 r6 r8 r14 r15 r17 r19 b7 b9 b10 b18
  · exact t403 h r4 r6 r8 r14 r15 r17 r19 b0 b7 b9 b10 b18
theorem t400 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x278896 h r4 r5 r6 r8 r14 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x475456 h r6 r8 r14 r16 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264532 h r2 r4 r6 r8 r11 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x147788 h r2 r3 r6 r8 r14 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x413716 h r2 r4 r12 r14 r17 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10880 h b7 b9 b11 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x32905 h b0 b3 b7 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x802897 h r0 r4 r6 r14 r18 r19)
  exact f1x558208 h b7 b10 b15 b19
theorem t399 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t400 h r4 r6 r8 r14 r17 r18 b7 b9 b10
  · exact t401 h r4 r6 r8 r14 r17 b7 b9 b10 b18
end A5.App.FQuadStar
