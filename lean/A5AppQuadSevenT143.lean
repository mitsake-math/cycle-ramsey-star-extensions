import A5AppQuadSevenT142
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t322 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x608777 h r0 r3 r9 r11 r14 r16 r19)
  exact f1x24624 h b4 b5 b13 b14
theorem t321 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  exact f1x270656 h b6 b8 b13 b18
theorem t320 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t321 h r0 r1 r9 r11 r16 r19 r20 b4 b13 b18
  · exact t322 h r0 r9 r11 r16 r19 r20 b1 b4 b13 b18
theorem t319 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t320 h r0 r9 r11 r16 r19 r20 b4 b13 b18
  · exact t323 h r0 r9 r11 r16 r19 b4 b13 b18 b20
theorem t318 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t319 h r0 r9 r11 r16 r19 b4 b13 b18
  · exact t328 h r0 r9 r11 r19 b4 b13 b16 b18
theorem t317 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x327692 h b2 b3 b16 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1310760 h b3 b5 b18 b20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t316 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1310760 h b3 b5 b18 b20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1579525 h r0 r2 r9 r11 r12 r19 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1608195 h r0 r1 r9 r11 r15 r19 r20)
  exact f1x299272 h b3 b8 b12 b15 b18
theorem t315 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x535332 h r2 r5 r8 r9 r11 r13 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  exact f1x299272 h b3 b8 b12 b15 b18
theorem t314 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t315 h r0 r2 r5 r9 r11 r13 r19 b3 b4 b18
  · exact t316 h r0 r2 r9 r11 r13 r19 b3 b4 b5 b18
theorem t313 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t314 h r0 r2 r9 r11 r13 r19 b3 b4 b18
  · exact t317 h r0 r9 r11 r13 r19 b2 b3 b4 b18
theorem t312 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b17:B 3 6) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1179668 h b2 b4 b17 b20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x536076 h r2 r3 r9 r10 r11 r13 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1312000 h b8 b10 b18 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x535332 h r2 r5 r8 r9 r11 r13 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x196656 h b4 b5 b16 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x614661 h r0 r2 r8 r13 r14 r16 r19)
  exact f1x1197088 h b5 b10 b14 b17 b20
theorem t311 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b7:B 1 3) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x196656 h b4 b5 b16 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  exact f1x328064 h b7 b8 b16 b18
end A5.App.FQuadSeven
