import A5AppQuadSevenT144
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t298 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x660052 h r2 r4 r6 r9 r12 r17 r19)
  exact f1x1057856 h b6 b10 b13 b20
theorem t297 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  exact f1x328064 h b7 b8 b16 b18
theorem t296 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t297 h r0 r1 r4 r9 r11 r12 r17 r19 b13 b16 b18 b20
  · exact t298 h r0 r4 r9 r11 r12 r17 r19 b1 b13 b16 b18 b20
theorem t295 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r19:R 4 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t296 h r0 r4 r9 r11 r12 r17 r19 b13 b16 b18 b20
  · exact t299 h r0 r4 r9 r11 r12 r19 b13 b16 b17 b18 b20
theorem t294 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r19:R 4 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1384960 h b9 b13 b16 b18 b20)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t295 h r0 r4 r9 r11 r12 r19 b13 b16 b18 b20
  · exact t302 h r0 r4 r9 r11 r19 b12 b13 b16 b18 b20
theorem t293 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x270656 h b6 b8 b13 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  exact f1x99072 h b8 b9 b15 b16
theorem t292 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  exact f1x266816 h b6 b9 b12 b18
theorem t291 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  exact f1x295552 h b7 b9 b15 b18
theorem t290 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t291 h r0 r4 r6 r8 r11 r19 r20 b9 b13 b16 b18
  · exact t292 h r0 r4 r8 r11 r19 r20 b6 b9 b13 b16 b18
theorem t289 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t290 h r0 r4 r8 r11 r19 r20 b9 b13 b16 b18
  · exact t293 h r0 r4 r11 r19 r20 b8 b9 b13 b16 b18
theorem t288 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100297 h r0 r3 r9 r11 r14 r15 r20)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t287 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r19:R 4 6) (r20:R 5 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x327692 h b2 b3 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186313 h r0 r3 r9 r11 r12 r17 r20)
  exact f1x229508 h b2 b7 b15 b16 b17
end A5.App.FQuadSeven
