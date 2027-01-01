import A5AppQuadSevenT17
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1822 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575500 h r2 r3 r6 r9 r11 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t1821 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1822 h r2 r3 r6 r9 r10 r11 r13 r20 b0 b1 b4 b5 b14
  · exact t1823 h r2 r3 r6 r9 r10 r13 r20 b0 b1 b4 b5 b11 b14
theorem t1820 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575500 h r2 r3 r6 r9 r11 r19 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  exact f1x524577 h b0 b5 b8 b19
theorem t1819 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  exact f1x266258 h b1 b4 b12 b18
theorem t1818 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1819 h r2 r3 r6 r7 r9 r14 r20 b0 b1 b4 b5
  · exact t1820 h r2 r3 r6 r9 r14 r20 b0 b1 b4 b5 b7
theorem t1817 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1818 h r2 r3 r6 r9 r14 r20 b0 b1 b4 b5
  · exact t1821 h r2 r3 r6 r9 r20 b0 b1 b4 b5 b14
theorem t1816 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1817 h r2 r3 r6 r9 r20 b0 b1 b4 b5
  · exact t1824 h r2 r3 r6 r20 b0 b1 b4 b5 b9
theorem t1815 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1816 h r2 r3 r6 r20 b0 b1 b4 b5
  · exact t1827 h r2 r3 r6 b0 b1 b4 b5 b20
theorem t1814 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x332900 h r2 r5 r6 r10 r12 r16 r18)
  exact f1x1921 h b0 b7 b8 b9 b10
theorem t1813 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x598372 h r2 r5 r6 r8 r13 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  exact f1x1180288 h b7 b9 b17 b20
theorem t1812 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1813 h r2 r3 r5 r6 r8 r11 r13 r16 b0 b1 b4 b7 b9
  · exact t1814 h r2 r3 r5 r6 r11 r13 r16 b0 b1 b4 b7 b8 b9
theorem t1811 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  exact f1x1376784 h b4 b9 b16 b18 b20
end A5.App.FQuadSeven
