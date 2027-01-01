import A5AppQuadSevenT61
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1294 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1293 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x13056 h b8 b9 b12 b13)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1294 h r1 r3 r4 r7 r10 r11 r13 r18 b0 b6 b8 b9 b12
  · exact t1295 h r1 r3 r4 r7 r10 r13 r18 b0 b6 b8 b9 b11 b12
theorem t1292 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055896 h r3 r4 r7 r10 r11 r12 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x269488 h r4 r5 r7 r10 r11 r12 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x270656 h b6 b8 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537748 h r2 r4 r7 r10 r12 r13 r19)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1291 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x595090 h r1 r4 r7 r10 r12 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x87192 h r3 r4 r7 r10 r12 r14 r16)
  exact f1x540992 h b6 b8 b14 b19
theorem t1290 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1291 h r1 r3 r4 r7 r10 r12 r16 b0 b6 b8 b9
  · exact t1292 h r1 r3 r4 r7 r10 r12 b0 b6 b8 b9 b16
theorem t1289 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1290 h r1 r3 r4 r7 r10 r12 b0 b6 b8 b9
  · exact t1293 h r1 r3 r4 r7 r10 b0 b6 b8 b9 b12
theorem t1288 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1065536 h b6 b9 b14 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  exact f1x30784 h b6 b11 b12 b13 b14
theorem t1287 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  exact f1x305152 h b11 b13 b15 b18
theorem t1286 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1287 h r1 r2 r3 r4 r7 r8 r10 r14 r16 b0 b6 b9 b11 b13
  · exact t1288 h r1 r2 r3 r4 r7 r8 r10 r16 b0 b6 b9 b11 b13 b14
theorem t1285 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1065536 h b6 b9 b14 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x281008 h r4 r5 r7 r8 r11 r14 r18)
  exact f1x1384960 h b9 b13 b16 b18 b20
theorem t1284 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r20:R 5 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1067416 h r3 r4 r7 r8 r11 r14 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t1283 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1284 h r1 r3 r4 r7 r8 r10 r11 r20 b0 b6 b9 b13
  · exact t1285 h r1 r3 r4 r7 r8 r10 r11 b0 b6 b9 b13 b20
end A5.App.FQuadSeven
