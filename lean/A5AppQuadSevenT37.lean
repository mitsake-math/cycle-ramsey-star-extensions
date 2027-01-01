import A5AppQuadSevenT36
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1594 (r1:R 0 2) (r8:R 1 4) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1595 h r1 r8 r10 b0 b7 b9
  · exact t1630 h r1 r8 b0 b7 b9 b10
theorem t1593 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x229508 h b2 b7 b15 b16 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x166020 h b2 b7 b11 b15 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x592674 h r1 r5 r8 r9 r11 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1592 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x198788 h b2 b7 b11 b16 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  exact f1x661504 h b11 b12 b17 b19
theorem t1591 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1179668 h b2 b4 b17 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52016 h r4 r5 r8 r9 r11 r14 r15)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x811008 h b13 b14 b18 b19
theorem t1590 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b17:B 3 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1591 h r1 r5 r8 r9 r10 r11 r15 b0 b2 b7 b17
  · exact t1592 h r1 r5 r8 r9 r10 r15 b0 b2 b7 b11 b17
theorem t1589 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1590 h r1 r5 r8 r9 r10 r15 b0 b2 b7 b17
  · exact t1593 h r1 r5 r8 r9 r10 b0 b2 b7 b15 b17
theorem t1588 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x61 h b0 b2 b3 b4 b5)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x172834 h r1 r5 r8 r9 r13 r15 r17)
  exact f1x12312 h b3 b4 b12 b13
theorem t1587 (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b7:B 1 3) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1188 h b2 b5 b7 b10)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  exact f1x1310760 h b3 b5 b18 b20
theorem t1586 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  exact f1x4169 h b0 b3 b6 b12
theorem t1585 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1584 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) (b14:B 2 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x172834 h r1 r5 r8 r9 r13 r15 r17)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1585 h r1 r4 r5 r6 r8 r9 r15 r17 b0 b2 b3 b7 b13 b14
  · exact t1586 h r1 r4 r5 r8 r9 r15 r17 b0 b2 b3 b6 b7 b13 b14
theorem t1583 (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1584 h r1 r4 r5 r8 r9 r15 r17 b0 b2 b3 b7 b14
  · exact t1587 h r1 r4 r8 r9 r15 r17 b0 b2 b3 b5 b7 b14
end A5.App.FQuadSeven
