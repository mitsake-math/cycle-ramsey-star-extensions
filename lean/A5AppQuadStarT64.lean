import A5AppQuadStarT63
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t422 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x529472 h b6 b10 b12 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264532 h r2 r4 r6 r8 r11 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x35602 h r1 r4 r8 r9 r11 r15)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x35416 h r3 r4 r6 r9 r11 r15)
  exact f1x270346 h b1 b3 b13 b18
theorem t421 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r19:R 4 6) (b7:B 1 3) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x542981 h r0 r2 r8 r11 r14 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x541458 h r1 r4 r8 r9 r14 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x804884 h r2 r4 r11 r14 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x609024 h r8 r9 r11 r14 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x526692 h r2 r5 r6 r8 r11 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x11020 h r2 r3 r8 r9 r11 r13)
  exact f1x73920 h b6 b7 b13 b16
theorem t420 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x6932 h r2 r4 r8 r9 r11 r12)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t421 h r2 r4 r8 r9 r11 r14 r19 b7 b10 b12 b17
  · exact t422 h r2 r4 r8 r9 r11 r14 b7 b10 b12 b17 b19
theorem t419 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t420 h r2 r4 r8 r9 r11 r14 b7 b10 b17
  · exact t423 h r2 r4 r8 r9 r14 b7 b10 b11 b17
theorem t418 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t419 h r2 r4 r8 r9 r14 b7 b10 b17
  · exact t426 h r2 r4 r8 r14 b7 b9 b10 b17
theorem t417 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t418 h r2 r4 r8 r14 b7 b10 b17
  · exact t431 h r4 r8 r14 b2 b7 b10 b17
theorem t416 (r4:R 0 5) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x721169 h r0 r4 r8 r16 r17 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x725010 h r1 r4 r12 r16 r17 r19)
  exact f1x8707 h b0 b1 b9 b13
theorem t415 (r4:R 0 5) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x549137 h r0 r4 r8 r13 r14 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x581652 h r2 r4 r13 r14 r15 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x188440 h r3 r4 r13 r14 r15 r17)
  exact f1x262665 h b0 b3 b9 b18
theorem t414 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266816 h b6 b9 b12 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x295552 h b7 b9 b15 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x787968 h b9 b10 b18 b19)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t415 h r4 r8 r12 r13 r14 r15 r17 r19 b6 b7 b9 b10 b18
  · exact t416 h r4 r8 r12 r14 r15 r17 r19 b6 b7 b9 b10 b13 b18
theorem t413 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x804884 h r2 r4 r11 r14 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x413716 h r2 r4 r12 r14 r17 r18)
  exact f1x529472 h b6 b10 b12 b19
theorem t412 (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x919570 h r1 r4 r11 r17 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x442386 h r1 r4 r14 r15 r17 r18)
  exact f1x558208 h b7 b10 b15 b19
theorem t411 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t412 h r1 r4 r8 r11 r14 r16 r17 r18 b6 b7 b9 b10 b13
  · exact t413 h r4 r8 r11 r14 r16 r17 r18 b1 b6 b7 b9 b10 b13
end A5.App.FQuadStar
