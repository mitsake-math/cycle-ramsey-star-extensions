import A5AppQuadSevenT131
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t454 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b3:B 0 4) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x1671168 h b15 b16 b19 b20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x983040 h b16 b17 b18 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x787968 h b9 b10 b18 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  exact f1x1384960 h b9 b13 b16 b18 b20
theorem t453 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x73008 h r4 r5 r8 r10 r11 r12 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x787968 h b9 b10 b18 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x86820 h r2 r5 r8 r9 r12 r14 r16)
  exact f1x1721344 h b10 b14 b17 b19 b20
theorem t452 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t453 h r0 r4 r5 r8 r11 r12 r16 b3 b18 b19 b20
  · exact t454 h r0 r4 r5 r8 r11 r12 b3 b16 b18 b19 b20
theorem t451 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t452 h r0 r4 r5 r8 r11 r12 b3 b18 b19 b20
  · exact t455 h r0 r4 r5 r8 r11 b3 b12 b18 b19 b20
theorem t450 (r0:R 0 1) (r11:R 2 3) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1310760 h b3 b5 b18 b20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1572888 h b3 b4 b19 b20)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t451 h r0 r4 r5 r8 r11 b3 b18 b19 b20
  · exact t456 h r0 r4 r5 r11 b3 b8 b18 b19 b20
theorem t449 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  exact f1x1474560 h b15 b17 b18 b20
theorem t448 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  exact f1x1179668 h b2 b4 b17 b20
theorem t447 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x786480 h b4 b5 b18 b19)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1376784 h b4 b9 b16 b18 b20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1319440 h b4 b9 b13 b18 b20)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t448 h r0 r3 r5 r8 r10 r11 r12 r13 r16 b4 b9 b18 b19 b20
  · exact t449 h r0 r3 r5 r8 r10 r11 r13 r16 b4 b9 b12 b18 b19 b20
theorem t446 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x1585152 h b12 b13 b19 b20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x811008 h b13 b14 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  exact f1x1384960 h b9 b13 b16 b18 b20
theorem t445 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b9:B 1 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1180288 h b7 b9 b17 b20)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x1474560 h b15 b17 b18 b20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x58520 h r3 r4 r7 r10 r13 r14 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t444 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b9:B 1 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t445 h r0 r3 r4 r8 r10 r11 r13 b9 b18 b19 b20
  · exact t446 h r0 r3 r4 r8 r10 r11 b9 b13 b18 b19 b20
theorem t443 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b9:B 1 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1573632 h b8 b9 b19 b20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x787968 h b9 b10 b18 b19)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t444 h r0 r3 r4 r8 r10 r11 b9 b18 b19 b20
  · exact t447 h r0 r3 r8 r10 r11 b4 b9 b18 b19 b20
end A5.App.FQuadSeven
