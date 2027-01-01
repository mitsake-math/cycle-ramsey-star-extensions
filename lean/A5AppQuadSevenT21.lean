import A5AppQuadSevenT20
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1786 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1787 h r2 r3 r5 r6 r9 b0 b1 b4
  · exact t1806 h r2 r3 r5 r6 b0 b1 b4 b9
theorem t1785 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1786 h r2 r3 r5 r6 b0 b1 b4
  · exact t1815 h r2 r3 r6 b0 b1 b4 b5
theorem t1784 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x660052 h r2 r4 r6 r9 r12 r17 r19)
  exact f1x1921 h b0 b7 b8 b9 b10
theorem t1783 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x409940 h r2 r4 r6 r8 r14 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182040 h r3 r4 r6 r8 r11 r17 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213336 h r3 r4 r6 r8 r14 r16 r17)
  exact f1x1115264 h b7 b10 b16 b20
theorem t1782 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1783 h r2 r3 r4 r6 r8 r11 r14 r17 b0 b1 b5 b7 b10
  · exact t1784 h r2 r3 r4 r6 r11 r14 r17 b0 b1 b5 b7 b8 b10
theorem t1781 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1069460 h r2 r4 r7 r8 r12 r14 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x152340 h r2 r4 r8 r9 r12 r14 r17)
  exact f1x1704992 h b5 b10 b17 b19 b20
theorem t1780 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1581260 h r2 r3 r6 r7 r13 r19 r20)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1779 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x549516 h r2 r3 r7 r9 r13 r14 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x574036 h r2 r4 r6 r9 r14 r15 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x543384 h r3 r4 r7 r9 r11 r14 r19)
  exact f1x305152 h b11 b13 b15 b18
theorem t1778 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x606424 h r3 r4 r6 r7 r14 r16 r19)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1779 h r2 r3 r4 r6 r7 r9 r14 r19 b0 b1 b5 b10 b16 b18
  · exact t1780 h r2 r3 r4 r6 r7 r14 r19 b0 b1 b5 b9 b10 b16 b18
theorem t1777 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1778 h r2 r3 r4 r6 r7 r14 r19 b0 b1 b5 b10
  · exact t1781 h r2 r3 r4 r6 r7 r14 b0 b1 b5 b10 b19
theorem t1776 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1777 h r2 r3 r4 r6 r7 r14 b0 b1 b5 b10
  · exact t1782 h r2 r3 r4 r6 r14 b0 b1 b5 b7 b10
theorem t1775 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x663892 h r2 r4 r6 r8 r13 r17 r19)
  exact f1x30722 h b1 b11 b12 b13 b14
end A5.App.FQuadSeven
