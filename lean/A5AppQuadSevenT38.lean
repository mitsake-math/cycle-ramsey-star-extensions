import A5AppQuadSevenT37
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1582 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x32905 h b0 b3 b7 b15)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1583 h r1 r4 r8 r9 r15 r17 b0 b2 b3 b7
  · exact t1588 h r1 r8 r9 r15 r17 b0 b2 b3 b4 b7
theorem t1581 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x100484 h b2 b7 b11 b15 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1580 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  exact f1x811008 h b13 b14 b18 b19
theorem t1579 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1580 h r1 r3 r6 r8 r9 r16 r17 b0 b2 b7 b11
  · exact t1581 h r1 r3 r6 r8 r9 r17 b0 b2 b7 b11 b16
theorem t1578 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1577 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  exact f1x811008 h b13 b14 b18 b19
theorem t1576 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1575 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x396810 h r1 r3 r9 r10 r11 r17 r18)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1576 h r1 r3 r4 r8 r9 r10 r11 r17 b0 b2 b7 b18 b20
  · exact t1577 h r1 r3 r8 r9 r10 r11 r17 b0 b2 b4 b7 b18 b20
theorem t1574 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1575 h r1 r3 r8 r9 r10 r11 r17 b0 b2 b7 b20
  · exact t1578 h r1 r3 r8 r9 r11 r17 b0 b2 b7 b10 b20
theorem t1573 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1574 h r1 r3 r8 r9 r11 r17 b0 b2 b7
  · exact t1579 h r1 r3 r8 r9 r17 b0 b2 b7 b11
theorem t1572 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1573 h r1 r3 r8 r9 r17 b0 b2 b7
  · exact t1582 h r1 r8 r9 r17 b0 b2 b3 b7
theorem t1571 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1572 h r1 r8 r9 r17 b0 b2 b7
  · exact t1589 h r1 r8 r9 b0 b2 b7 b17
end A5.App.FQuadSeven
