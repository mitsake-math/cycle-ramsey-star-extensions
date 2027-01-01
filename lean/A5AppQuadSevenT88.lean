import A5AppQuadSevenT87
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t982 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t981 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t982 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r19 b0 b14 b17 b20
  · exact t983 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r19 b0 b11 b14 b17 b20
theorem t980 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t981 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r19 b0 b14 b17 b20
  · exact t984 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r19 b0 b10 b14 b17 b20
theorem t979 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t980 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r19 b0 b14 b17 b20
  · exact t987 h r1 r2 r3 r4 r5 r6 r7 r8 r9 b0 b14 b17 b19 b20
theorem t978 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1331200 h b12 b14 b18 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t977 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x144040 h r3 r5 r7 r9 r12 r13 r17)
  exact f1x811008 h b13 b14 b18 b19
theorem t976 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t977 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r12 r17 b0 b10 b14 b19 b20
  · exact t978 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r17 b0 b10 b12 b14 b19 b20
theorem t975 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b12:B 2 4) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1331200 h b12 b14 b18 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t974 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  exact f1x1671168 h b15 b16 b19 b20
theorem t973 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t974 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r12 r17 b0 b14 b19 b20
  · exact t975 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r17 b0 b12 b14 b19 b20
theorem t972 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t973 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r17 b0 b14 b19 b20
  · exact t976 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r17 b0 b10 b14 b19 b20
theorem t971 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b14:B 2 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  exact f1x1132544 h b11 b14 b16 b20
end A5.App.FQuadSeven
