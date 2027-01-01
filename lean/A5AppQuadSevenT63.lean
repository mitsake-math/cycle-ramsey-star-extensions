import A5AppQuadSevenT62
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1282 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1283 h r1 r3 r4 r7 r8 r10 r11 b0 b6 b9 b13
  · exact t1286 h r1 r3 r4 r7 r8 r10 b0 b6 b9 b11 b13
theorem t1281 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x599178 h r1 r3 r7 r10 r13 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x91404 h r2 r3 r8 r10 r13 r14 r16)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  exact f1x575488 h b11 b14 b15 b19
theorem t1280 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1279 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1278 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x535704 h r3 r4 r7 r10 r11 r13 r19)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1279 h r1 r3 r4 r7 r8 r10 r11 r13 r20 b0 b6 b9 b17 b19
  · exact t1280 h r1 r3 r4 r7 r8 r10 r11 r13 b0 b6 b9 b17 b19 b20
theorem t1277 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1278 h r1 r3 r4 r7 r8 r10 r11 r13 b0 b6 b9
  · exact t1281 h r1 r3 r4 r7 r8 r10 r13 b0 b6 b9 b11
theorem t1276 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1277 h r1 r3 r4 r7 r8 r10 r13 b0 b6 b9
  · exact t1282 h r1 r3 r4 r7 r8 r10 b0 b6 b9 b13
theorem t1275 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1276 h r1 r3 r4 r7 r8 r10 b0 b6 b9
  · exact t1289 h r1 r3 r4 r7 r10 b0 b6 b8 b9
theorem t1274 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1573632 h b8 b9 b19 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1119308 h r2 r3 r6 r10 r12 r16 r20)
  exact f1x823552 h b8 b12 b15 b18 b19
theorem t1273 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x595090 h r1 r4 r7 r10 r12 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x599178 h r1 r3 r7 r10 r13 r16 r19)
  exact f1x13056 h b8 b9 b12 b13
theorem t1272 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x99072 h b8 b9 b15 b16)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1273 h r1 r2 r3 r4 r6 r7 r10 r16 r19 b0 b8 b9 b15 b18
  · exact t1274 h r1 r2 r3 r4 r6 r7 r10 r16 b0 b8 b9 b15 b18 b19
theorem t1271 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x1573632 h b8 b9 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  exact f1x1384960 h b9 b13 b16 b18 b20
end A5.App.FQuadSeven
