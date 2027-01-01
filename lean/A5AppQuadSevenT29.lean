import A5AppQuadSevenT28
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1690 (r2:R 0 3) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1691 h r2 r3 r6 b0 b1
  · exact t1830 h r2 r6 b0 b1 b3
theorem t1689 (r2:R 0 3) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1690 h r2 r6 b0 b1
  · exact t1891 h r2 b0 b1 b6
theorem t1688 (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1689 h r2 b0 b1
  · exact t1940 h b0 b1 b2
theorem t1687 (r1:R 0 2) (r6:R 1 2) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x99072 h b8 b9 b15 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t1686 (r1:R 0 2) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1685 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  exact f1x1180288 h b7 b9 b17 b20
theorem t1684 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103536 h r4 r5 r6 r10 r12 r15 r16)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x298096 h r4 r5 r6 r10 r11 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1683 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1684 h r1 r4 r6 r10 r15 r16 b0 b7 b8 b9
  · exact t1685 h r1 r4 r6 r10 r15 b0 b7 b8 b9 b16
theorem t1682 (r1:R 0 2) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1683 h r1 r4 r6 r10 r15 b0 b7 b8 b9
  · exact t1686 h r1 r6 r10 r15 b0 b4 b7 b8 b9
theorem t1681 (r1:R 0 2) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1921 h b0 b7 b8 b9 b10)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x961 h b0 b6 b7 b8 b9)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1682 h r1 r6 r10 r15 b0 b7 b8 b9
  · exact t1687 h r1 r6 r10 b0 b7 b8 b9 b15
theorem t1680 (r1:R 0 2) (r6:R 1 2) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x165120 h b8 b10 b15 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  exact f1x328064 h b7 b8 b16 b18
theorem t1679 (r1:R 0 2) (r6:R 1 2) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  exact f1x1312000 h b8 b10 b18 b20
end A5.App.FQuadSeven
