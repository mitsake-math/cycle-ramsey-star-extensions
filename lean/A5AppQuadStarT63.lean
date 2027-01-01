import A5AppQuadStarT62
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t434 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x541458 h r1 r4 r8 r9 r14 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t433 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x84513 h r0 r5 r9 r11 r14 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x608280 h r3 r4 r11 r14 r16 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x329987 h r0 r1 r8 r11 r16 r18)
  exact f1x295552 h b7 b9 b15 b18
theorem t432 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x51489 h r0 r5 r8 r11 r14 r15)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x549137 h r0 r4 r8 r13 r14 r19)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t433 h r0 r4 r5 r8 r11 r14 r16 r19 b2 b7 b10 b13 b15 b17
  · exact t434 h r0 r4 r5 r8 r11 r14 r19 b2 b7 b10 b13 b15 b16 b17
theorem t431 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x132101 h b0 b2 b10 b17)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t432 h r0 r4 r5 r8 r11 r14 b2 b7 b10 b17
  · exact t435 h r0 r4 r5 r8 r14 b2 b7 b10 b11 b17
theorem t430 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (r16:R 3 5) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10880 h b7 b9 b11 b13)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x74060 h r2 r3 r6 r8 r13 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x32905 h b0 b3 b7 b15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x78085 h r0 r2 r8 r12 r13 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x549137 h r0 r4 r8 r13 r14 r19)
  exact f1x558208 h b7 b10 b15 b19
theorem t429 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x787968 h b9 b10 b18 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x264532 h r2 r4 r6 r8 r11 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x313392 h r4 r5 r11 r14 r15 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x329987 h r0 r1 r8 r11 r16 r18)
  exact f1x131233 h b0 b5 b7 b17
theorem t428 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x542981 h r0 r2 r8 r11 r14 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x804884 h r2 r4 r11 r14 r18 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x608280 h r3 r4 r11 r14 r16 r19)
  exact f1x262665 h b0 b3 b9 b18
theorem t427 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t428 h r2 r4 r8 r11 r14 r16 r19 b7 b9 b10 b17
  · exact t429 h r2 r4 r8 r11 r14 r16 b7 b9 b10 b17 b19
theorem t426 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x198144 h b9 b10 b16 b17)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t427 h r2 r4 r8 r11 r14 r16 b7 b9 b10 b17
  · exact t430 h r2 r4 r8 r14 r16 b7 b9 b10 b11 b17
theorem t425 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x541458 h r1 r4 r8 r9 r14 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x541272 h r3 r4 r6 r9 r14 r19)
  exact f1x34826 h b1 b3 b11 b15
theorem t424 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x37460 h r2 r4 r6 r9 r12 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x49508 h r2 r5 r6 r8 r14 r15)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573509 h r0 r2 r6 r14 r15 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t423 (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t424 h r2 r4 r6 r8 r9 r14 r15 b7 b10 b11 b17
  · exact t425 h r2 r4 r6 r8 r9 r14 b7 b10 b11 b15 b17
end A5.App.FQuadStar
