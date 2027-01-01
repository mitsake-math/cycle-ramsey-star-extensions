import A5AppQuadSevenT71
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1174 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1175 h r1 r2 r3 r4 r6 r7 r8 r9 r10 r17 r20 b0 b5 b14 b19
  · exact t1176 h r1 r2 r3 r4 r6 r7 r8 r9 r10 r17 b0 b5 b14 b19 b20
theorem t1173 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1174 h r1 r2 r3 r4 r6 r7 r8 r9 r10 r17 b0 b5 b14 b19
  · exact t1179 h r1 r2 r3 r4 r6 r7 r8 r9 r10 b0 b5 b14 b17 b19
theorem t1172 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1132544 h b11 b14 b16 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1171 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1170 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1171 h r1 r2 r3 r4 r6 r7 r9 r10 r11 r19 b0 b5 b14 b17 b20
  · exact t1172 h r1 r2 r3 r4 r6 r7 r9 r10 r19 b0 b5 b11 b14 b17 b20
theorem t1169 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (r20:R 5 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  exact f1x184320 h b12 b14 b15 b17
theorem t1168 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1169 h r1 r2 r3 r4 r6 r7 r9 r10 r19 r20 b0 b5 b14 b17
  · exact t1170 h r1 r2 r3 r4 r6 r7 r9 r10 r19 b0 b5 b14 b17 b20
theorem t1167 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x658008 h r3 r4 r6 r9 r11 r17 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t1166 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1167 h r1 r2 r3 r4 r6 r7 r9 r10 r17 r19 b0 b5 b14
  · exact t1168 h r1 r2 r3 r4 r6 r7 r9 r10 r19 b0 b5 b14 b17
theorem t1165 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1166 h r1 r2 r3 r4 r6 r7 r9 r10 r19 b0 b5 b14
  · exact t1173 h r1 r2 r3 r4 r6 r7 r9 r10 b0 b5 b14 b19
theorem t1164 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1474560 h b15 b17 b18 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1163 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  exact f1x983040 h b16 b17 b18 b19
end A5.App.FQuadSeven
