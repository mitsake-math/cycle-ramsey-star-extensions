import A5AppQuadSevenT46
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1474 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1475 h r1 r2 r5 r6 r7 r8 r9 r13 r19 b0 b3 b4 b12 b18
  · exact t1476 h r1 r2 r5 r6 r7 r8 r9 r13 b0 b3 b4 b12 b18 b19
theorem t1473 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x1572888 h b3 b4 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x595462 h r1 r2 r9 r10 r12 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  exact f1x1384464 h b4 b13 b16 b18 b20
theorem t1472 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r20:R 5 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1184518 h r1 r2 r8 r9 r12 r17 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  exact f1x98328 h b3 b4 b15 b16
theorem t1471 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1472 h r1 r2 r5 r7 r8 r9 r12 r20 b0 b3 b4 b18
  · exact t1473 h r1 r2 r5 r7 r8 r9 r12 b0 b3 b4 b18 b20
theorem t1470 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1471 h r1 r2 r5 r7 r8 r9 r12 b0 b3 b4 b18
  · exact t1474 h r1 r2 r5 r7 r8 r9 b0 b3 b4 b12 b18
theorem t1469 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1470 h r1 r2 r5 r7 r8 r9 b0 b3 b4 b18
  · exact t1477 h r1 r5 r7 r8 r9 b0 b2 b3 b4 b18
theorem t1468 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  exact f1x525321 h b0 b3 b10 b19
theorem t1467 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  exact f1x1179668 h b2 b4 b17 b20
theorem t1466 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1467 h r1 r5 r6 r7 r9 r15 r18 b0 b2 b3 b4 b8
  · exact t1468 h r1 r5 r7 r9 r15 r18 b0 b2 b3 b4 b6 b8
theorem t1465 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  exact f1x1179668 h b2 b4 b17 b20
theorem t1464 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t1463 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1464 h r1 r5 r7 r8 r9 r11 r15 r18 b0 b2 b3 b4 b16
  · exact t1465 h r1 r5 r7 r8 r9 r15 r18 b0 b2 b3 b4 b11 b16
end A5.App.FQuadSeven
