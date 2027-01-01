import A5AppQuadSevenT141
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t334 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t335 h r0 r11 r13 r19 r20 b4 b9 b18
  · exact t344 h r0 r11 r13 r19 b4 b9 b18 b20
theorem t333 (r0:R 0 1) (r11:R 2 3) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t334 h r0 r11 r13 r19 b4 b9 b18
  · exact t355 h r0 r11 r19 b4 b9 b13 b18
theorem t332 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  exact f1x98328 h b3 b4 b15 b16
theorem t331 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  exact f1x266258 h b1 b4 b12 b18
theorem t330 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  exact f1x110592 h b12 b13 b15 b16
theorem t329 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t330 h r0 r1 r3 r9 r11 r19 r20 b4 b13 b16 b18
  · exact t331 h r0 r3 r9 r11 r19 r20 b1 b4 b13 b16 b18
theorem t328 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1384464 h b4 b13 b16 b18 b20)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t329 h r0 r3 r9 r11 r19 r20 b4 b13 b16 b18
  · exact t332 h r0 r9 r11 r19 r20 b3 b4 b13 b16 b18
theorem t327 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  exact f1x1056802 h b1 b5 b13 b20
theorem t326 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  exact f1x1310760 h b3 b5 b18 b20
theorem t325 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608777 h r0 r3 r9 r11 r14 r16 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x24624 h b4 b5 b13 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  exact f1x1331200 h b12 b14 b18 b20
theorem t324 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t325 h r0 r1 r3 r9 r11 r16 r19 b4 b13 b18 b20
  · exact t326 h r0 r1 r9 r11 r16 r19 b3 b4 b13 b18 b20
theorem t323 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t324 h r0 r1 r9 r11 r16 r19 b4 b13 b18 b20
  · exact t327 h r0 r9 r11 r16 r19 b1 b4 b13 b18 b20
end A5.App.FQuadSeven
