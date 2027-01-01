import A5AppQuadSevenT23
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1750 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1751 h r2 r3 r4 r5 r6 r9 r11 r12 r14 r15 b0 b1 b7 b8 b10
  · exact t1752 h r2 r3 r4 r5 r6 r9 r11 r12 r14 b0 b1 b7 b8 b10 b15
theorem t1749 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x328064 h b7 b8 b16 b18
theorem t1748 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1749 h r2 r3 r4 r5 r6 r9 r10 r11 r12 b0 b1 b7 b8
  · exact t1750 h r2 r3 r4 r5 r6 r9 r11 r12 b0 b1 b7 b8 b10
theorem t1747 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1748 h r2 r3 r4 r5 r6 r9 r11 r12 b0 b1 b7 b8
  · exact t1753 h r2 r3 r4 r5 r6 r11 r12 b0 b1 b7 b8 b9
theorem t1746 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1115264 h b7 b10 b16 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  exact f1x787968 h b9 b10 b18 b19
theorem t1745 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x598372 h r2 r5 r6 r8 r13 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x344420 h r2 r5 r6 r8 r14 r16 r18)
  exact f1x787968 h b9 b10 b18 b19
theorem t1744 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1745 h r2 r3 r4 r5 r6 r8 r11 r13 r14 r16 b0 b1 b7 b9 b10
  · exact t1746 h r2 r3 r4 r5 r6 r8 r11 r13 r14 b0 b1 b7 b9 b10 b16
theorem t1743 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  exact f1x1180288 h b7 b9 b17 b20
theorem t1742 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1743 h r2 r3 r4 r5 r6 r8 r10 r11 r13 b0 b1 b7 b9
  · exact t1744 h r2 r3 r4 r5 r6 r8 r11 r13 b0 b1 b7 b9 b10
theorem t1741 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  exact f1x1115264 h b7 b10 b16 b20
theorem t1740 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1331200 h b12 b14 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t1739 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  exact f1x1585152 h b12 b13 b19 b20
end A5.App.FQuadSeven
