import A5AppQuadSevenT148
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t250 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b2:B 0 3) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1583241 h r0 r3 r7 r11 r13 r19 r20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  exact f1x36870 h b1 b2 b12 b15
theorem t249 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b2:B 0 3) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t250 h r0 r4 r7 r8 r11 r13 r19 r20 b2 b15 b17 b18
  · exact t251 h r0 r4 r8 r11 r13 r19 r20 b2 b7 b15 b17 b18
theorem t248 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (r20:R 5 6) (b2:B 0 3) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100049 h r0 r4 r8 r11 r14 r15 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x568337 h r0 r4 r10 r11 r13 r15 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  exact f1x1188 h b2 b5 b7 b10
theorem t247 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t248 h r0 r4 r8 r11 r13 r15 r19 r20 b2 b17 b18
  · exact t249 h r0 r4 r8 r11 r13 r19 r20 b2 b15 b17 b18
theorem t246 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b18:B 4 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x665873 h r0 r4 r8 r11 r13 r17 r19)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t247 h r0 r4 r8 r11 r13 r19 r20 b17 b18
  · exact t252 h r0 r4 r8 r11 r13 r19 b17 b18 b20
theorem t245 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b18:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t246 h r0 r4 r8 r11 r13 r19 b18
  · exact t255 h r0 r4 r11 r13 r19 b8 b18
theorem t244 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r19:R 4 6) (b18:B 4 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t245 h r0 r4 r11 r13 r19 b18
  · exact t270 h r0 r4 r11 r19 b13 b18
theorem t243 (r0:R 0 1) (r11:R 2 3) (r19:R 4 6) (b18:B 4 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t244 h r0 r4 r11 r19 b18
  · exact t305 h r0 r11 r19 b4 b18
theorem t242 (r0:R 0 1) (r11:R 2 3) (b18:B 4 5) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t243 h r0 r11 r19 b18
  · exact t360 h r0 r11 b18 b19
theorem t241 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  exact f1x24624 h b4 b5 b13 b14
theorem t240 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1575500 h r2 r3 r6 r9 r11 r19 r20)
  exact f1x198144 h b9 b10 b16 b17
theorem t239 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t240 h r0 r2 r3 r6 r11 r18 r19 r20 b1 b5 b10 b14 b17
  · exact t241 h r0 r2 r6 r11 r18 r19 r20 b1 b3 b5 b10 b14 b17
end A5.App.FQuadSeven
