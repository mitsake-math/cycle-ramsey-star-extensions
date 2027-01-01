import A5AppQuadSevenT53
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1390 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b14:B 2 6) (b15:B 3 4) (b20:B 5 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x396562 h r1 r4 r8 r10 r11 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x395632 h r4 r5 r6 r8 r11 r17 r18)
  exact f1x1057856 h b6 b10 b13 b20
theorem t1389 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x281008 h r4 r5 r7 r8 r11 r14 r18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1390 h r1 r4 r5 r7 r8 r11 r17 r18 b0 b2 b3 b14 b15 b20
  · exact t1391 h r1 r4 r5 r7 r8 r11 r18 b0 b2 b3 b14 b15 b17 b20
theorem t1388 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1389 h r1 r4 r5 r7 r8 r11 r18 b0 b2 b3 b15
  · exact t1392 h r1 r4 r5 r7 r8 r11 b0 b2 b3 b15 b18
theorem t1387 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1388 h r1 r4 r5 r7 r8 r11 b0 b2 b3 b15
  · exact t1393 h r1 r4 r5 r7 r8 b0 b2 b3 b11 b15
theorem t1386 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x86448 h r4 r5 r7 r8 r12 r14 r16)
  exact f1x1065536 h b6 b9 b14 b20
theorem t1385 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x53936 h r4 r5 r7 r9 r12 r14 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t1384 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1385 h r1 r4 r5 r7 r8 r9 r11 r12 r15 b0 b2 b3 b6
  · exact t1386 h r1 r4 r5 r7 r8 r11 r12 r15 b0 b2 b3 b6 b9
theorem t1383 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x327692 h b2 b3 b16 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x311536 h r4 r5 r6 r7 r14 r15 r18)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1382 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103536 h r4 r5 r6 r10 r12 r15 r16)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1381 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b14:B 2 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  exact f1x262665 h b0 b3 b9 b18
theorem t1380 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x115056 h r4 r5 r6 r8 r14 r15 r16)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1381 h r1 r4 r5 r6 r7 r8 r15 r16 r19 b0 b2 b3 b14 b20
  · exact t1382 h r1 r4 r5 r6 r7 r8 r15 r16 b0 b2 b3 b14 b19 b20
theorem t1379 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1380 h r1 r4 r5 r6 r7 r8 r15 r16 b0 b2 b3
  · exact t1383 h r1 r4 r5 r6 r7 r8 r15 b0 b2 b3 b16
end A5.App.FQuadSeven
