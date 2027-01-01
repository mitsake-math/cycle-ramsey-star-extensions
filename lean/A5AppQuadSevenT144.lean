import A5AppQuadSevenT143
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t310 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b7:B 1 3) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608777 h r0 r3 r9 r11 r14 r16 r19)
  exact f1x147648 h b6 b7 b14 b17
theorem t309 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1583241 h r0 r3 r7 r11 r13 r19 r20)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t310 h r0 r3 r9 r11 r13 r16 r19 r20 b4 b7 b17 b18
  · exact t311 h r0 r3 r9 r11 r13 r19 r20 b4 b7 b16 b17 b18
theorem t308 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x666121 h r0 r3 r9 r11 r13 r17 r19)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t309 h r0 r3 r9 r11 r13 r19 r20 b4 b17 b18
  · exact t312 h r0 r3 r9 r11 r13 r19 b4 b17 b18 b20
theorem t307 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t308 h r0 r3 r9 r11 r13 r19 b4 b18
  · exact t313 h r0 r9 r11 r13 r19 b3 b4 b18
theorem t306 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t307 h r0 r9 r11 r13 r19 b4 b18
  · exact t318 h r0 r9 r11 r19 b4 b13 b18
theorem t305 (r0:R 0 1) (r11:R 2 3) (r19:R 4 6) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t306 h r0 r9 r11 r19 b4 b18
  · exact t333 h r0 r11 r19 b4 b9 b18
theorem t304 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x574036 h r2 r4 r6 r9 r14 r15 r19)
  exact f1x270656 h b6 b8 b13 b18
theorem t303 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  exact f1x1115264 h b7 b10 b16 b20
theorem t302 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1331200 h b12 b14 b18 b20)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t303 h r0 r1 r4 r9 r11 r14 r15 r19 b12 b13 b16 b18 b20
  · exact t304 h r0 r4 r9 r11 r14 r15 r19 b1 b12 b13 b16 b18 b20
theorem t301 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b2:B 0 3) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  exact f1x1115264 h b7 b10 b16 b20
theorem t300 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  exact f1x1312000 h b8 b10 b18 b20
theorem t299 (r0:R 0 1) (r4:R 0 5) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r19:R 4 6) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x221184 h b13 b14 b16 b17)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x1474560 h b15 b17 b18 b20)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t300 h r0 r2 r4 r9 r11 r12 r14 r15 r19 b13 b16 b17 b18 b20
  · exact t301 h r0 r4 r9 r11 r12 r14 r15 r19 b2 b13 b16 b17 b18 b20
end A5.App.FQuadSeven
