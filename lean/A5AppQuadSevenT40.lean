import A5AppQuadSevenT39
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1558 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1638726 h r1 r2 r6 r8 r16 r19 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x592674 h r1 r5 r8 r9 r11 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x606982 h r1 r2 r8 r9 r14 r16 r19)
  exact f1x19584 h b7 b10 b11 b14
theorem t1557 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1558 h r1 r2 r3 r5 r6 r8 r9 r16 r19 b0 b7 b10 b15 b17
  · exact t1559 h r1 r2 r3 r5 r6 r8 r9 r19 b0 b7 b10 b15 b16 b17
theorem t1556 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1115264 h b7 b10 b16 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x115056 h r4 r5 r6 r8 r14 r15 r16)
  exact f1x1721344 h b10 b14 b17 b19 b20
theorem t1555 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r20:R 5 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1098502 h r1 r2 r8 r9 r14 r15 r20)
  exact f1x19584 h b7 b10 b11 b14
theorem t1554 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1555 h r1 r2 r5 r6 r8 r9 r15 r20 b0 b7 b10 b17
  · exact t1556 h r1 r2 r5 r6 r8 r9 r15 b0 b7 b10 b17 b20
theorem t1553 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1554 h r1 r2 r5 r6 r8 r9 r15 b0 b7 b10 b17
  · exact t1557 h r1 r2 r5 r6 r8 r9 b0 b7 b10 b15 b17
theorem t1552 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1115264 h b7 b10 b16 b20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1590304 h b5 b10 b14 b19 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1551 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x660052 h r2 r4 r6 r9 r12 r17 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t1550 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1638726 h r1 r2 r6 r8 r16 r19 r20)
  exact f1x1049617 h b0 b4 b10 b20
theorem t1549 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x664326 h r1 r2 r8 r9 r13 r17 r19)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1550 h r1 r2 r6 r8 r9 r16 r17 r19 b0 b7 b10 b13 b18
  · exact t1551 h r1 r2 r6 r8 r9 r17 r19 b0 b7 b10 b13 b16 b18
theorem t1548 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1549 h r1 r2 r6 r8 r9 r17 r19 b0 b7 b10
  · exact t1552 h r1 r2 r6 r8 r9 r17 b0 b7 b10 b19
theorem t1547 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1548 h r1 r2 r6 r8 r9 r17 b0 b7 b10
  · exact t1553 h r1 r2 r6 r8 r9 b0 b7 b10 b17
end A5.App.FQuadSeven
