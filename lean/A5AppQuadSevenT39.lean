import A5AppQuadSevenT38
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1570 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  exact f1x1057856 h b6 b10 b13 b20
theorem t1569 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1184518 h r1 r2 r8 r9 r12 r17 r20)
  exact f1x1115264 h b7 b10 b16 b20
theorem t1568 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1569 h r1 r2 r5 r8 r9 r11 r12 r17 b0 b6 b7 b10 b14
  · exact t1570 h r1 r2 r5 r8 r9 r11 r17 b0 b6 b7 b10 b12 b14
theorem t1567 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  exact f1x1115264 h b7 b10 b16 b20
theorem t1566 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x58148 h r2 r5 r8 r9 r13 r14 r15)
  exact f1x1057856 h b6 b10 b13 b20
theorem t1565 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1566 h r1 r2 r5 r8 r9 r11 r14 r15 b0 b6 b7 b10 b17
  · exact t1567 h r1 r2 r5 r8 r9 r11 r14 b0 b6 b7 b10 b15 b17
theorem t1564 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1184518 h r1 r2 r8 r9 r12 r17 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x152340 h r2 r4 r8 r9 r12 r14 r17)
  exact f1x1049617 h b0 b4 b10 b20
theorem t1563 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x156428 h r2 r3 r8 r9 r13 r14 r17)
  exact f1x73920 h b6 b7 b13 b16
theorem t1562 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1563 h r1 r2 r3 r8 r9 r14 r17 b0 b6 b7 b10
  · exact t1564 h r1 r2 r8 r9 r14 r17 b0 b3 b6 b7 b10
theorem t1561 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1562 h r1 r2 r8 r9 r14 r17 b0 b6 b7 b10
  · exact t1565 h r1 r2 r8 r9 r14 b0 b6 b7 b10 b17
theorem t1560 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1561 h r1 r2 r8 r9 r14 b0 b6 b7 b10
  · exact t1568 h r1 r2 r8 r9 b0 b6 b7 b10 b14
theorem t1559 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1115264 h b7 b10 b16 b20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  exact f1x231552 h b7 b11 b15 b16 b17
end A5.App.FQuadSeven
