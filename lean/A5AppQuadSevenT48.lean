import A5AppQuadSevenT47
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1462 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x1049617 h b0 b4 b10 b20
theorem t1461 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t1460 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1461 h r1 r5 r6 r7 r8 r16 r18 b0 b2 b3 b4
  · exact t1462 h r1 r5 r7 r8 r16 r18 b0 b2 b3 b4 b6
theorem t1459 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1460 h r1 r5 r7 r8 r16 r18 b0 b2 b3 b4
  · exact t1463 h r1 r5 r7 r8 r18 b0 b2 b3 b4 b16
theorem t1458 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1459 h r1 r5 r7 r8 r18 b0 b2 b3 b4
  · exact t1466 h r1 r5 r7 r18 b0 b2 b3 b4 b8
theorem t1457 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b12:B 2 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  exact f1x561416 h b3 b8 b12 b15 b19
theorem t1456 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  exact f1x1049617 h b0 b4 b10 b20
theorem t1455 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1454 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1455 h r1 r2 r5 r7 r9 r10 r12 r18 b0 b3 b4 b8 b14 b17
  · exact t1456 h r1 r2 r5 r7 r9 r12 r18 b0 b3 b4 b8 b10 b14 b17
theorem t1453 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1454 h r1 r2 r5 r7 r9 r12 r18 b0 b3 b4 b8
  · exact t1457 h r1 r2 r5 r7 r9 r18 b0 b3 b4 b8 b12
theorem t1452 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x1572888 h b3 b4 b19 b20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1122832 h b4 b9 b13 b16 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1451 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  exact f1x575488 h b11 b14 b15 b19
end A5.App.FQuadSeven
