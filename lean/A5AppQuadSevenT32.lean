import A5AppQuadSevenT31
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1654 (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1655 h r1 r2 r4 r9 r10 r12 r15 b0 b6 b7 b8
  · exact t1656 h r1 r2 r9 r10 r12 r15 b0 b4 b6 b7 b8
theorem t1653 (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1654 h r1 r2 r9 r10 r12 r15 b0 b6 b7 b8
  · exact t1657 h r1 r2 r9 r10 r15 b0 b6 b7 b8 b12
theorem t1652 (r1:R 0 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1653 h r1 r2 r9 r10 r15 b0 b6 b7 b8
  · exact t1660 h r1 r9 r10 r15 b0 b2 b6 b7 b8
theorem t1651 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  exact f1x198788 h b2 b7 b11 b16 b17
theorem t1650 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b14:B 2 6) (b20:B 5 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t1649 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) (b14:B 2 6) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x107624 h r3 r5 r6 r10 r13 r15 r16)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1648 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x116234 h r1 r3 r9 r10 r14 r15 r16)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1649 h r1 r3 r5 r6 r9 r10 r15 r16 b0 b2 b7 b8 b14 b20
  · exact t1650 h r1 r3 r6 r9 r10 r15 r16 b0 b2 b5 b7 b8 b14 b20
theorem t1647 (r1:R 0 2) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1648 h r1 r3 r6 r9 r10 r15 r16 b0 b2 b7 b8
  · exact t1651 h r1 r3 r6 r9 r10 r15 b0 b2 b7 b8 b16
theorem t1646 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x328064 h b7 b8 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x6528 h b7 b8 b11 b12)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x655744 h b7 b8 b17 b19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x790792 h b3 b8 b12 b18 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1645 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x304228 h r2 r5 r6 r10 r13 r15 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1644 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b14:B 2 6) (b20:B 5 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t1643 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x312838 h r1 r2 r9 r10 r14 r15 r18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1644 h r1 r2 r6 r9 r10 r15 r17 r18 b0 b7 b8 b14 b20
  · exact t1645 h r1 r2 r6 r9 r10 r15 r18 b0 b7 b8 b14 b17 b20
end A5.App.FQuadSeven
