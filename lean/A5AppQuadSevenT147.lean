import A5AppQuadSevenT146
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t274 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b7:B 1 3) (b10:B 1 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  exact f1x1188 h b2 b5 b7 b10
theorem t273 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b10:B 1 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t274 h r0 r4 r9 r11 r12 r16 r19 r20 b7 b10 b13 b18
  · exact t275 h r0 r4 r11 r12 r16 r19 r20 b7 b9 b10 b13 b18
theorem t272 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x597009 h r0 r4 r10 r11 r12 r16 r19)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t273 h r0 r4 r11 r12 r16 r19 r20 b10 b13 b18
  · exact t276 h r0 r4 r11 r12 r16 r19 b10 b13 b18 b20
theorem t271 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t272 h r0 r4 r11 r12 r16 r19 b13 b18
  · exact t277 h r0 r4 r11 r16 r19 b12 b13 b18
theorem t270 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r19:R 4 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t271 h r0 r4 r11 r16 r19 b13 b18
  · exact t284 h r0 r4 r11 r19 b13 b16 b18
theorem t269 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x668165 h r0 r2 r9 r12 r13 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t268 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x667793 h r0 r4 r7 r12 r13 r17 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t267 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x299272 h b3 b8 b12 b15 b18)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t268 h r0 r4 r7 r11 r12 r13 r19 b3 b8 b15 b18
  · exact t269 h r0 r4 r11 r12 r13 r19 b3 b7 b8 b15 b18
theorem t266 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x37056 h b6 b7 b12 b15)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x666121 h r0 r3 r9 r11 r13 r17 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x328064 h b7 b8 b16 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t265 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1583241 h r0 r3 r7 r11 r13 r19 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x535704 h r3 r4 r7 r10 r11 r13 r19)
  exact f1x1312000 h b8 b10 b18 b20
theorem t264 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t265 h r0 r3 r4 r7 r11 r13 r19 b8 b12 b15 b18
  · exact t266 h r0 r3 r4 r11 r13 r19 b7 b8 b12 b15 b18
theorem t263 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x666121 h r0 r3 r9 r11 r13 r17 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x328064 h b7 b8 b16 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608777 h r0 r3 r9 r11 r14 r16 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x597009 h r0 r4 r10 r11 r12 r16 r19)
  exact f1x165120 h b8 b10 b15 b17
end A5.App.FQuadSeven
