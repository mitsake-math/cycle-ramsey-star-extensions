import A5AppQuadSevenT24
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1738 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1739 h r2 r3 r4 r5 r6 r8 r9 r10 r11 r18 b0 b1 b7 b12 b13 b14
  · exact t1740 h r2 r3 r4 r5 r6 r8 r9 r10 r11 b0 b1 b7 b12 b13 b14 b18
theorem t1737 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x281876 h r2 r4 r8 r10 r11 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1736 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1737 h r2 r3 r4 r5 r6 r8 r9 r10 r11 r14 b0 b1 b7 b12 b13
  · exact t1738 h r2 r3 r4 r5 r6 r8 r9 r10 r11 b0 b1 b7 b12 b13 b14
theorem t1735 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b12:B 2 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x535332 h r2 r5 r8 r9 r11 r13 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1734 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b12:B 2 4) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1735 h r2 r3 r4 r5 r6 r8 r9 r10 r11 r13 b0 b1 b7 b12
  · exact t1736 h r2 r3 r4 r5 r6 r8 r9 r10 r11 b0 b1 b7 b12 b13
theorem t1733 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055524 h r2 r5 r8 r9 r11 r12 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t1732 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1733 h r2 r3 r4 r5 r6 r8 r9 r10 r11 r12 b0 b1 b7
  · exact t1734 h r2 r3 r4 r5 r6 r8 r9 r10 r11 b0 b1 b7 b12
theorem t1731 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1732 h r2 r3 r4 r5 r6 r8 r9 r10 r11 b0 b1 b7
  · exact t1741 h r2 r3 r4 r5 r6 r8 r9 r11 b0 b1 b7 b10
theorem t1730 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1731 h r2 r3 r4 r5 r6 r8 r9 r11 b0 b1 b7
  · exact t1742 h r2 r3 r4 r5 r6 r8 r11 b0 b1 b7 b9
theorem t1729 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1730 h r2 r3 r4 r5 r6 r8 r11 b0 b1 b7
  · exact t1747 h r2 r3 r4 r5 r6 r11 b0 b1 b7 b8
theorem t1728 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1331200 h b12 b14 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t1727 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  exact f1x1585152 h b12 b13 b19 b20
end A5.App.FQuadSeven
