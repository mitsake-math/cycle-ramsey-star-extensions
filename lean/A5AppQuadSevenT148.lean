import A5AppQuadSevenT147
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t262 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x667793 h r0 r4 r7 r12 r13 r17 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t261 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t262 h r0 r3 r4 r7 r11 r12 r13 r19 b8 b15 b18
  · exact t263 h r0 r3 r4 r11 r12 r13 r19 b7 b8 b15 b18
theorem t260 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t261 h r0 r3 r4 r11 r12 r13 r19 b8 b15 b18
  · exact t264 h r0 r3 r4 r11 r13 r19 b8 b12 b15 b18
theorem t259 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t260 h r0 r3 r4 r11 r13 r19 b8 b15 b18
  · exact t267 h r0 r4 r11 r13 r19 b3 b8 b15 b18
theorem t258 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (r20:R 5 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x328064 h b7 b8 b16 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1984 h b6 b7 b8 b9 b10)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  exact f1x1122 h b1 b5 b6 b10
theorem t257 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (r20:R 5 6) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1583241 h r0 r3 r7 r11 r13 r19 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  exact f1x21760 h b8 b10 b12 b14
theorem t256 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b8:B 1 4) (b18:B 4 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x568337 h r0 r4 r10 r11 r13 r15 r19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1312000 h b8 b10 b18 b20)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t257 h r0 r4 r7 r11 r13 r15 r19 r20 b6 b8 b10 b18
  · exact t258 h r0 r4 r11 r13 r15 r19 r20 b6 b7 b8 b10 b18
theorem t255 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b8:B 1 4) (b18:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t256 h r0 r4 r11 r13 r15 r19 b8 b18
  · exact t259 h r0 r4 r11 r13 r19 b8 b15 b18
theorem t254 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1310760 h b3 b5 b18 b20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1197088 h b5 b10 b14 b17 b20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x608529 h r0 r4 r8 r11 r14 r16 r19)
  exact f1x1115264 h b7 b10 b16 b20
theorem t253 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b10:B 1 6) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x534960 h r4 r5 r7 r8 r11 r13 r19)
  exact f1x1180288 h b7 b9 b17 b20
theorem t252 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x1474560 h b15 b17 b18 b20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x568337 h r0 r4 r10 r11 r13 r15 r19)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t253 h r0 r4 r5 r8 r11 r13 r15 r19 b10 b17 b18 b20
  · exact t254 h r0 r4 r8 r11 r13 r15 r19 b5 b10 b17 b18 b20
theorem t251 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b2:B 0 3) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x229508 h b2 b7 b15 b16 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608529 h r0 r4 r8 r11 r14 r16 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  exact f1x147462 h b1 b2 b14 b17
end A5.App.FQuadSeven
