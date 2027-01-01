import A5AppQuadSevenT63
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1270 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r15:R 3 4) (r20:R 5 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1086610 h r1 r4 r7 r10 r12 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1090698 h r1 r3 r7 r10 r13 r15 r20)
  exact f1x13056 h b8 b9 b12 b13
theorem t1269 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1270 h r1 r3 r4 r6 r7 r10 r15 r20 b0 b8 b9 b18
  · exact t1271 h r1 r3 r4 r6 r7 r10 r15 b0 b8 b9 b18 b20
theorem t1268 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1269 h r1 r3 r4 r6 r7 r10 r15 b0 b8 b9 b18
  · exact t1272 h r1 r3 r4 r6 r7 r10 b0 b8 b9 b15 b18
theorem t1267 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x99072 h b8 b9 b15 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  exact f1x184320 h b12 b14 b15 b17
theorem t1266 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x298096 h r4 r5 r6 r10 r11 r15 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1265 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (r20:R 5 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  exact f1x524577 h b0 b5 b8 b19
theorem t1264 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1265 h r1 r3 r4 r6 r7 r10 r15 r18 r20 b0 b8 b9 b14 b17
  · exact t1266 h r1 r3 r4 r6 r7 r10 r15 r18 b0 b8 b9 b14 b17 b20
theorem t1263 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1264 h r1 r3 r4 r6 r7 r10 r15 r18 b0 b8 b9
  · exact t1267 h r1 r3 r4 r6 r7 r10 r18 b0 b8 b9 b15
theorem t1262 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1263 h r1 r3 r4 r6 r7 r10 r18 b0 b8 b9
  · exact t1268 h r1 r3 r4 r6 r7 r10 b0 b8 b9 b18
theorem t1261 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1132544 h b11 b14 b16 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1260 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x396562 h r1 r4 r8 r10 r11 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x281876 h r2 r4 r8 r10 r11 r14 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t1259 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1384960 h b9 b13 b16 b18 b20)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1260 h r1 r2 r3 r4 r5 r6 r7 r8 r10 r11 r18 b0 b9 b13 b16 b20
  · exact t1261 h r1 r2 r3 r4 r5 r6 r7 r8 r10 r18 b0 b9 b11 b13 b16 b20
end A5.App.FQuadSeven
