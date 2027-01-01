import A5AppQuadSevenT58
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1330 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1331 h r1 r3 r4 r5 r6 r7 r8 r14 r16 b0 b9 b10 b20
  · exact t1332 h r1 r3 r4 r5 r6 r7 r8 r16 b0 b9 b10 b14 b20
theorem t1329 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1330 h r1 r3 r4 r5 r6 r7 r8 r16 b0 b9 b10 b20
  · exact t1333 h r1 r3 r4 r5 r6 r7 r8 b0 b9 b10 b16 b20
theorem t1328 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1329 h r1 r3 r4 r5 r6 r7 r8 b0 b9 b10 b20
  · exact t1336 h r1 r3 r4 r5 r6 r7 b0 b8 b9 b10 b20
theorem t1327 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1328 h r1 r3 r4 r5 r6 r7 b0 b9 b10 b20
  · exact t1337 h r1 r3 r4 r5 r7 b0 b6 b9 b10 b20
theorem t1326 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r20:R 5 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1067416 h r3 r4 r7 r8 r11 r14 r20)
  exact f1x68160 h b6 b9 b11 b16
theorem t1325 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  exact f1x198144 h b9 b10 b16 b17
theorem t1324 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r20:R 5 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1857 h b0 b6 b8 b9 b10)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1325 h r1 r3 r7 r8 r13 r20 b0 b6 b9 b10
  · exact t1326 h r1 r3 r7 r8 r20 b0 b6 b9 b10 b13
theorem t1323 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r20:R 5 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x787968 h b9 b10 b18 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  exact f1x99072 h b8 b9 b15 b16
theorem t1322 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r18:R 4 5) (r20:R 5 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  exact f1x198144 h b9 b10 b16 b17
theorem t1321 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r20:R 5 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1322 h r1 r3 r6 r7 r18 r20 b0 b8 b9 b10
  · exact t1323 h r1 r3 r6 r7 r20 b0 b8 b9 b10 b18
theorem t1320 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x198144 h b9 b10 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t1319 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r16:R 3 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  exact f1x575488 h b11 b14 b15 b19
end A5.App.FQuadSeven
