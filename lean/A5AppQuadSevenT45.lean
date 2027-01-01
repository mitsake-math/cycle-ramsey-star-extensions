import A5AppQuadSevenT44
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1498 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1499 h r1 r2 r4 r5 r6 r8 r9 r10 r15 r16 b0 b7 b11 b17
  · exact t1500 h r1 r2 r4 r5 r6 r8 r9 r10 r15 b0 b7 b11 b16 b17
theorem t1497 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52016 h r4 r5 r8 r9 r11 r14 r15)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x811008 h b13 b14 b18 b19
theorem t1496 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1497 h r1 r2 r4 r5 r6 r8 r9 r10 r11 r15 b0 b7 b17
  · exact t1498 h r1 r2 r4 r5 r6 r8 r9 r10 r15 b0 b7 b11 b17
theorem t1495 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1494 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1495 h r1 r2 r4 r6 r8 r9 r10 r15 r17 b0 b7
  · exact t1496 h r1 r2 r4 r6 r8 r9 r10 r15 b0 b7 b17
theorem t1493 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1494 h r1 r2 r4 r6 r8 r9 r10 r15 b0 b7
  · exact t1503 h r1 r2 r6 r8 r9 r10 r15 b0 b4 b7
theorem t1492 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1493 h r1 r2 r6 r8 r9 r10 r15 b0 b7
  · exact t1510 h r1 r2 r6 r8 r9 r10 b0 b7 b15
theorem t1491 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1492 h r1 r2 r6 r8 r9 r10 b0 b7
  · exact t1527 h r1 r2 r8 r9 r10 b0 b6 b7
theorem t1490 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1491 h r1 r2 r8 r9 r10 b0 b7
  · exact t1546 h r1 r2 r8 r9 b0 b7 b10
theorem t1489 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1490 h r1 r2 r8 r9 b0 b7
  · exact t1571 h r1 r8 r9 b0 b2 b7
theorem t1488 (r1:R 0 2) (r8:R 1 4) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1489 h r1 r8 r9 b0 b7
  · exact t1594 h r1 r8 b0 b7 b9
theorem t1487 (r1:R 0 2) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1488 h r1 r8 b0 b7
  · exact t1637 h r1 b0 b7 b8
end A5.App.FQuadSeven
