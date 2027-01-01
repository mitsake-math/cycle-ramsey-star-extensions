import A5AppQuadSevenT133
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t430 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t431 h r0 r3 r9 r11 r14 b18 b19 b20
  · exact t438 h r0 r3 r9 r11 b14 b18 b19 b20
theorem t429 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t430 h r0 r3 r9 r11 b18 b19 b20
  · exact t443 h r0 r3 r11 b9 b18 b19 b20
theorem t428 (r0:R 0 1) (r11:R 2 3) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t429 h r0 r3 r11 b18 b19 b20
  · exact t450 h r0 r11 b3 b18 b19 b20
theorem t427 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1086052 h r2 r5 r6 r9 r12 r15 r20)
  exact f1x327692 h b2 b3 b16 b18
theorem t426 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1217027 h r0 r1 r9 r12 r15 r17 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  exact f1x655744 h b7 b8 b17 b19
theorem t425 (r0:R 0 1) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t426 h r0 r1 r5 r9 r11 r12 r15 r20 b3 b4 b8 b18 b19
  · exact t427 h r0 r5 r9 r11 r12 r15 r20 b1 b3 b4 b8 b18 b19
theorem t424 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x330 h b1 b3 b6 b8)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1217027 h r0 r1 r9 r12 r15 r17 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  exact f1x655744 h b7 b8 b17 b19
theorem t423 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t422 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x787968 h b9 b10 b18 b19)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t423 h r0 r4 r5 r6 r9 r11 r12 r15 r20 b3 b8 b10 b18 b19
  · exact t424 h r0 r4 r5 r9 r11 r12 r15 r20 b3 b6 b8 b10 b18 b19
theorem t421 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1086548 h r2 r4 r6 r10 r12 r15 r20)
  exact f1x655372 h b2 b3 b17 b19
theorem t420 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1152003 h r0 r1 r10 r12 r15 r16 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1086610 h r1 r4 r7 r10 r12 r15 r20)
  exact f1x328064 h b7 b8 b16 b18
theorem t419 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t420 h r0 r1 r4 r10 r11 r12 r15 r20 b3 b8 b18 b19
  · exact t421 h r0 r4 r10 r11 r12 r15 r20 b1 b3 b8 b18 b19
end A5.App.FQuadSeven
