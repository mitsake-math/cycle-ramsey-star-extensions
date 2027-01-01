import A5AppQuadSevenT22
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1762 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x54804 h r2 r4 r9 r10 r12 r14 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x152216 h r3 r4 r7 r9 r12 r14 r17)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1761 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1577172 h r2 r4 r6 r7 r12 r19 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1069460 h r2 r4 r7 r8 r12 r14 r20)
  exact f1x524577 h b0 b5 b8 b19
theorem t1760 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x283796 h r2 r4 r7 r10 r12 r14 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x87192 h r3 r4 r7 r10 r12 r14 r16)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1761 h r2 r3 r4 r6 r7 r10 r12 r14 r20 b0 b1 b5 b16 b18
  · exact t1762 h r2 r3 r4 r6 r7 r10 r12 r14 b0 b1 b5 b16 b18 b20
theorem t1759 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1760 h r2 r3 r4 r6 r7 r10 r12 r14 b0 b1 b5
  · exact t1763 h r2 r3 r4 r6 r7 r10 r14 b0 b1 b5 b12
theorem t1758 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1759 h r2 r3 r4 r6 r7 r10 r14 b0 b1 b5
  · exact t1764 h r2 r3 r4 r6 r10 r14 b0 b1 b5 b7
theorem t1757 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1758 h r2 r3 r4 r6 r10 r14 b0 b1 b5
  · exact t1767 h r2 r3 r4 r6 r10 b0 b1 b5 b14
theorem t1756 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1757 h r2 r3 r4 r6 r10 b0 b1 b5
  · exact t1776 h r2 r3 r4 r6 b0 b1 b5 b10
theorem t1755 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1754 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1086548 h r2 r4 r6 r10 r12 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x304228 h r2 r5 r6 r10 r13 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566356 h r2 r4 r6 r10 r13 r15 r19)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1753 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1921 h b0 b7 b8 b9 b10)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1754 h r2 r3 r4 r5 r6 r10 r11 r12 r13 r15 b0 b1 b7 b8 b9
  · exact t1755 h r2 r3 r4 r5 r6 r10 r11 r12 r13 b0 b1 b7 b8 b9 b15
theorem t1752 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575500 h r2 r3 r6 r9 r11 r19 r20)
  exact f1x1312000 h b8 b10 b18 b20
theorem t1751 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1086052 h r2 r5 r6 r9 r12 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  exact f1x1312000 h b8 b10 b18 b20
end A5.App.FQuadSeven
