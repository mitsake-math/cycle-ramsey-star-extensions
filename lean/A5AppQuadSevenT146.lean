import A5AppQuadSevenT145
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t286 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t287 h r0 r4 r9 r11 r12 r19 r20 b13 b16 b18
  · exact t288 h r0 r4 r9 r11 r19 r20 b12 b13 b16 b18
theorem t285 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t286 h r0 r4 r9 r11 r19 r20 b13 b16 b18
  · exact t289 h r0 r4 r11 r19 r20 b9 b13 b16 b18
theorem t284 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r19:R 4 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t285 h r0 r4 r11 r19 r20 b13 b16 b18
  · exact t294 h r0 r4 r11 r19 b13 b16 b18 b20
theorem t283 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x270656 h b6 b8 b13 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608529 h r0 r4 r8 r11 r14 r16 r19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1331200 h b12 b14 b18 b20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t282 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b8:B 1 4) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x13056 h b8 b9 b12 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x299272 h b3 b8 b12 b15 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  exact f1x1331200 h b12 b14 b18 b20
theorem t281 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608529 h r0 r4 r8 r11 r14 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  exact f1x1331200 h b12 b14 b18 b20
theorem t280 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t281 h r0 r1 r4 r6 r8 r11 r16 r19 b3 b12 b13 b18
  · exact t282 h r0 r1 r4 r6 r11 r16 r19 b3 b8 b12 b13 b18
theorem t279 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x592984 h r3 r4 r6 r10 r11 r16 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1312000 h b8 b10 b18 b20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608529 h r0 r4 r8 r11 r14 r16 r19)
  exact f1x1331200 h b12 b14 b18 b20
theorem t278 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t279 h r0 r3 r4 r6 r11 r16 r19 b12 b13 b18
  · exact t280 h r0 r4 r6 r11 r16 r19 b3 b12 b13 b18
theorem t277 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t278 h r0 r4 r6 r11 r16 r19 b12 b13 b18
  · exact t283 h r0 r4 r11 r16 r19 b6 b12 b13 b18
theorem t276 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b10:B 1 6) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1057856 h b6 b10 b13 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1312000 h b8 b10 b18 b20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608529 h r0 r4 r8 r11 r14 r16 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x592240 h r4 r5 r6 r8 r11 r16 r19)
  exact f1x1197088 h b5 b10 b14 b17 b20
theorem t275 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x608529 h r0 r4 r8 r11 r14 r16 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x270656 h b6 b8 b13 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  exact f1x295552 h b7 b9 b15 b18
end A5.App.FQuadSeven
