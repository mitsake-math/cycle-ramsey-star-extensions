import A5AppQuadSevenT140
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t346 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t347 h r0 r1 r3 r10 r11 r13 r16 r19 b4 b9 b18 b20
  · exact t348 h r0 r3 r10 r11 r13 r16 r19 b1 b4 b9 b18 b20
theorem t345 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t346 h r0 r3 r10 r11 r13 r16 r19 b4 b9 b18 b20
  · exact t349 h r0 r3 r11 r13 r16 r19 b4 b9 b10 b18 b20
theorem t344 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1376784 h b4 b9 b16 b18 b20)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t345 h r0 r3 r11 r13 r16 r19 b4 b9 b18 b20
  · exact t352 h r0 r11 r13 r16 r19 b3 b4 b9 b18 b20
theorem t343 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  exact f1x99072 h b8 b9 b15 b16
theorem t342 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (r20:R 5 6) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1583241 h r0 r3 r7 r11 r13 r19 r20)
  exact f1x327692 h b2 b3 b16 b18
theorem t341 (r0:R 0 1) (r2:R 0 3) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  exact f1x328064 h b7 b8 b16 b18
theorem t340 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t341 h r0 r2 r11 r13 r15 r19 r20 b4 b9 b16 b18
  · exact t342 h r0 r11 r13 r15 r19 r20 b2 b4 b9 b16 b18
theorem t339 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t340 h r0 r11 r13 r15 r19 r20 b4 b9 b16 b18
  · exact t343 h r0 r11 r13 r19 r20 b4 b9 b15 b16 b18
theorem t338 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t337 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1583241 h r0 r3 r7 r11 r13 r19 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x266816 h b6 b9 b12 b18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x603141 h r0 r2 r10 r12 r13 r16 r19)
  exact f1x1984 h b6 b7 b8 b9 b10
theorem t336 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t337 h r0 r3 r11 r13 r16 r19 r20 b4 b9 b18
  · exact t338 h r0 r11 r13 r16 r19 r20 b3 b4 b9 b18
theorem t335 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t336 h r0 r11 r13 r16 r19 r20 b4 b9 b18
  · exact t339 h r0 r11 r13 r19 r20 b4 b9 b16 b18
end A5.App.FQuadSeven
