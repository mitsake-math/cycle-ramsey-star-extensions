import A5AppQuadSevenT54
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1378 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1379 h r1 r4 r5 r6 r7 r8 r15 b0 b2 b3
  · exact t1384 h r1 r4 r5 r7 r8 r15 b0 b2 b3 b6
theorem t1377 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1378 h r1 r4 r5 r7 r8 r15 b0 b2 b3
  · exact t1387 h r1 r4 r5 r7 r8 b0 b2 b3 b15
theorem t1376 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1585152 h b12 b13 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1375 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172834 h r1 r5 r8 r9 r13 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t1374 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x823304 h b3 b12 b15 b18 b19)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1375 h r1 r2 r4 r5 r6 r7 r8 r9 r10 r13 r15 b0 b3 b12 b18 b19
  · exact t1376 h r1 r2 r4 r5 r6 r7 r8 r9 r10 r15 b0 b3 b12 b13 b18 b19
theorem t1373 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x305152 h b11 b13 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x664326 h r1 r2 r8 r9 r13 r17 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t1372 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x592674 h r1 r5 r8 r9 r11 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1371 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1372 h r1 r2 r4 r5 r6 r7 r8 r9 r11 r19 b0 b3 b12 b15 b18
  · exact t1373 h r1 r2 r4 r5 r6 r7 r8 r9 r19 b0 b3 b11 b12 b15 b18
theorem t1370 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x565922 h r1 r5 r7 r9 r13 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1369 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1370 h r1 r2 r4 r5 r6 r7 r8 r9 r15 r19 b0 b3 b12 b18
  · exact t1371 h r1 r2 r4 r5 r6 r7 r8 r9 r19 b0 b3 b12 b15 b18
theorem t1368 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1369 h r1 r2 r4 r5 r6 r7 r8 r9 r19 b0 b3 b12 b18
  · exact t1374 h r1 r2 r4 r5 r6 r7 r8 r9 b0 b3 b12 b18 b19
theorem t1367 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x345350 h r1 r2 r8 r10 r14 r16 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  exact f1x661504 h b11 b12 b17 b19
end A5.App.FQuadSeven
