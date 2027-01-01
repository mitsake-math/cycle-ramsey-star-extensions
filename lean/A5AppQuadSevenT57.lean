import A5AppQuadSevenT56
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1354 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b9:B 1 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283796 h r2 r4 r7 r10 r12 r14 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x269488 h r4 r5 r7 r10 r11 r12 r18)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1353 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b9:B 1 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1354 h r1 r2 r4 r5 r7 r8 r10 r12 r18 b0 b3 b9
  · exact t1355 h r1 r2 r4 r5 r7 r8 r12 r18 b0 b3 b9 b10
theorem t1352 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1671168 h b15 b16 b19 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1351 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b3:B 0 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1350 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1351 h r1 r2 r4 r5 r7 r8 r9 r10 r12 r16 b0 b3 b15 b18 b19
  · exact t1352 h r1 r2 r4 r5 r7 r8 r9 r10 r12 b0 b3 b15 b16 b18 b19
theorem t1349 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1348 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1349 h r1 r2 r4 r5 r7 r8 r9 r10 r12 r18 b0 b3 b15 b19
  · exact t1350 h r1 r2 r4 r5 r7 r8 r9 r10 r12 b0 b3 b15 b18 b19
theorem t1347 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x54804 h r2 r4 r9 r10 r12 r14 r15)
  exact f1x221184 h b13 b14 b16 b17
theorem t1346 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1347 h r1 r2 r4 r5 r7 r8 r9 r10 r12 r15 b0 b3 b19
  · exact t1348 h r1 r2 r4 r5 r7 r8 r9 r10 r12 b0 b3 b15 b19
theorem t1345 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1344 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1345 h r1 r2 r4 r5 r7 r8 r9 r12 r19 b0 b3
  · exact t1346 h r1 r2 r4 r5 r7 r8 r9 r12 b0 b3 b19
theorem t1343 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1344 h r1 r2 r4 r5 r7 r8 r9 r12 b0 b3
  · exact t1353 h r1 r2 r4 r5 r7 r8 r12 b0 b3 b9
end A5.App.FQuadSeven
