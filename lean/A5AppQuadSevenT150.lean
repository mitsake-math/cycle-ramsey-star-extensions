import A5AppQuadSevenT149
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t238 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1640521 h r0 r3 r6 r11 r16 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1575500 h r2 r3 r6 r9 r11 r19 r20)
  exact f1x198144 h b9 b10 b16 b17
theorem t237 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1583365 h r0 r2 r8 r11 r13 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  exact f1x221184 h b13 b14 b16 b17
theorem t236 (r0:R 0 1) (r1:R 0 2) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x147648 h b6 b7 b14 b17)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t237 h r0 r1 r2 r6 r8 r11 r18 r19 r20 b5 b7 b10 b14 b17
  · exact t238 h r0 r1 r2 r6 r11 r18 r19 r20 b5 b7 b8 b10 b14 b17
theorem t235 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  exact f1x196656 h b4 b5 b16 b17
theorem t234 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1583241 h r0 r3 r7 r11 r13 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  exact f1x26112 h b9 b10 b13 b14
theorem t233 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t234 h r0 r1 r3 r7 r11 r18 r19 r20 b5 b10 b14 b17
  · exact t235 h r0 r1 r7 r11 r18 r19 r20 b3 b5 b10 b14 b17
theorem t232 (r0:R 0 1) (r1:R 0 2) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t233 h r0 r1 r7 r11 r18 r19 r20 b5 b10 b14 b17
  · exact t236 h r0 r1 r11 r18 r19 r20 b5 b7 b10 b14 b17
theorem t231 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1197088 h b5 b10 b14 b17 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x672800 h b5 b10 b14 b17 b19)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t232 h r0 r1 r11 r18 r19 r20 b5 b10 b14 b17
  · exact t239 h r0 r11 r18 r19 r20 b1 b5 b10 b14 b17
theorem t230 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  exact f1x21760 h b8 b10 b12 b14
theorem t229 (r0:R 0 1) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  exact f1x540682 h b1 b3 b14 b19
theorem t228 (r0:R 0 1) (r1:R 0 2) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1446019 h r0 r1 r7 r12 r17 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  exact f1x540992 h b6 b8 b14 b19
theorem t227 (r0:R 0 1) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t228 h r0 r1 r11 r12 r17 r18 r20 b5 b10 b14 b19
  · exact t229 h r0 r11 r12 r17 r18 r20 b1 b5 b10 b14 b19
end A5.App.FQuadSeven
