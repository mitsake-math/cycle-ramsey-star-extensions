import A5AppQuadSevenT59
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1318 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1319 h r1 r3 r5 r6 r7 r8 r16 r20 b0 b4 b9 b10
  · exact t1320 h r1 r3 r5 r6 r7 r8 r20 b0 b4 b9 b10 b16
theorem t1317 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x198144 h b9 b10 b16 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x26112 h b9 b10 b13 b14)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x787968 h b9 b10 b18 b19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x672800 h b5 b10 b14 b17 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  exact f1x575488 h b11 b14 b15 b19
theorem t1316 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1182040 h r3 r4 r6 r8 r11 r17 r20)
  exact f1x305152 h b11 b13 b15 b18
theorem t1315 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1316 h r1 r3 r4 r6 r7 r8 r17 r20 b0 b9 b10
  · exact t1317 h r1 r3 r4 r6 r7 r8 r20 b0 b9 b10 b17
theorem t1314 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1315 h r1 r3 r4 r6 r7 r8 r20 b0 b9 b10
  · exact t1318 h r1 r3 r6 r7 r8 r20 b0 b4 b9 b10
theorem t1313 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1314 h r1 r3 r6 r7 r8 r20 b0 b9 b10
  · exact t1321 h r1 r3 r6 r7 r20 b0 b8 b9 b10
theorem t1312 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1313 h r1 r3 r6 r7 r20 b0 b9 b10
  · exact t1324 h r1 r3 r7 r20 b0 b6 b9 b10
theorem t1311 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1312 h r1 r3 r7 r20 b0 b9 b10
  · exact t1327 h r1 r3 r7 b0 b9 b10 b20
theorem t1310 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1122832 h b4 b9 b13 b16 b20)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x336400 h b4 b9 b13 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  exact f1x110592 h b12 b13 b15 b16
theorem t1309 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1319440 h b4 b9 b13 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  exact f1x305152 h b11 b13 b15 b18
theorem t1308 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x24624 h b4 b5 b13 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x330856 h r3 r5 r6 r10 r11 r16 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t1307 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1308 h r1 r3 r6 r7 r10 r16 r18 b0 b4 b9 b13
  · exact t1309 h r1 r3 r6 r7 r10 r16 b0 b4 b9 b13 b18
end A5.App.FQuadSeven
