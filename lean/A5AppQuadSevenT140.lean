import A5AppQuadSevenT139
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t358 (r0:R 0 1) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  exact f1x270346 h b1 b3 b13 b18
theorem t357 (r0:R 0 1) (r1:R 0 2) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1642627 h r0 r1 r7 r12 r16 r19 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  exact f1x270656 h b6 b8 b13 b18
theorem t356 (r0:R 0 1) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t357 h r0 r1 r11 r12 r16 r19 r20 b4 b9 b13 b18
  · exact t358 h r0 r11 r12 r16 r19 r20 b1 b4 b9 b13 b18
theorem t355 (r0:R 0 1) (r11:R 2 3) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1319440 h b4 b9 b13 b18 b20)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x336400 h b4 b9 b13 b16 b18)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t356 h r0 r11 r12 r16 r19 r20 b4 b9 b13 b18
  · exact t359 h r0 r11 r16 r19 r20 b4 b9 b12 b13 b18
theorem t354 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x598372 h r2 r5 r6 r8 r13 r16 r19)
  exact f1x294932 h b2 b4 b15 b18
theorem t353 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  exact f1x1180288 h b7 b9 b17 b20
theorem t352 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1310760 h b3 b5 b18 b20)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t353 h r0 r1 r5 r8 r11 r13 r16 r19 b3 b4 b9 b18 b20
  · exact t354 h r0 r5 r8 r11 r13 r16 r19 b1 b3 b4 b9 b18 b20
theorem t351 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  exact f1x1180288 h b7 b9 b17 b20
theorem t350 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t349 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1584 h b4 b5 b9 b10)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1312000 h b8 b10 b18 b20)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t350 h r0 r3 r5 r6 r8 r11 r13 r16 r19 b4 b9 b10 b18 b20
  · exact t351 h r0 r3 r5 r8 r11 r13 r16 r19 b4 b6 b9 b10 b18 b20
theorem t348 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x599116 h r2 r3 r6 r10 r13 r16 r19)
  exact f1x1179668 h b2 b4 b17 b20
theorem t347 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x631811 h r0 r1 r10 r13 r15 r16 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x599178 h r1 r3 r7 r10 r13 r16 r19)
  exact f1x295552 h b7 b9 b15 b18
end A5.App.FQuadSeven
