import A5AppQuadSevenT132
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t442 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x1474560 h b15 b17 b18 b20)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x983040 h b16 b17 b18 b19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1721344 h b10 b14 b17 b19 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t441 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b5:B 0 6) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x786480 h b4 b5 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x1590304 h b5 b10 b14 b19 b20
theorem t440 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x144040 h r3 r5 r7 r9 r12 r13 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x540992 h b6 b8 b14 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  exact f1x328064 h b7 b8 b16 b18
theorem t439 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t440 h r0 r3 r5 r9 r11 r12 r13 r17 b14 b18 b19 b20
  · exact t441 h r0 r3 r9 r11 r12 r13 r17 b5 b14 b18 b19 b20
theorem t438 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x1331200 h b12 b14 b18 b20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x811008 h b13 b14 b18 b19)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t439 h r0 r3 r9 r11 r12 r13 r17 b14 b18 b19 b20
  · exact t442 h r0 r3 r9 r11 r12 r13 b14 b17 b18 b19 b20
theorem t437 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1474560 h b15 b17 b18 b20)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1671168 h b15 b16 b19 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1585152 h b12 b13 b19 b20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x823552 h b8 b12 b15 b18 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x156428 h r2 r3 r8 r9 r13 r14 r17)
  exact f1x36870 h b1 b2 b12 b15
theorem t436 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b5:B 0 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x786480 h b4 b5 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x52760 h r3 r4 r9 r10 r11 r14 r15)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1312000 h b8 b10 b18 b20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1704992 h b5 b10 b17 b19 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x188689 h r0 r4 r8 r13 r14 r15 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  exact f1x1056802 h b1 b5 b13 b20
theorem t435 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b13:B 2 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x1585152 h b12 b13 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x983040 h b16 b17 b18 b19)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1384464 h b4 b13 b16 b18 b20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x152216 h r3 r4 r7 r9 r12 r14 r17)
  exact f1x1115264 h b7 b10 b16 b20
theorem t434 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x58024 h r3 r5 r7 r9 r13 r14 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x655744 h b7 b8 b17 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  exact f1x1115264 h b7 b10 b16 b20
theorem t433 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t434 h r0 r3 r5 r9 r11 r13 r14 r15 b18 b19 b20
  · exact t435 h r0 r3 r5 r9 r11 r14 r15 b13 b18 b19 b20
theorem t432 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t433 h r0 r3 r5 r9 r11 r14 r15 b18 b19 b20
  · exact t436 h r0 r3 r9 r11 r14 r15 b5 b18 b19 b20
theorem t431 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t432 h r0 r3 r9 r11 r14 r15 b18 b19 b20
  · exact t437 h r0 r3 r9 r11 r14 b15 b18 b19 b20
end A5.App.FQuadSeven
