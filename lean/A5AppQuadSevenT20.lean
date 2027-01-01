import A5AppQuadSevenT19
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1798 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1799 h r2 r3 r5 r6 r9 r11 r18 b0 b1 b4 b13
  · exact t1802 h r2 r3 r5 r6 r9 r11 b0 b1 b4 b13 b18
theorem t1797 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1798 h r2 r3 r5 r6 r9 r11 b0 b1 b4 b13
  · exact t1803 h r2 r3 r5 r6 r9 b0 b1 b4 b11 b13
theorem t1796 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x594532 h r2 r5 r6 r9 r12 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t1795 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x535332 h r2 r5 r8 r9 r11 r13 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  exact f1x1064978 h b1 b4 b14 b20
theorem t1794 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1795 h r2 r3 r5 r6 r8 r9 r11 r13 r16 b0 b1 b4 b7
  · exact t1796 h r2 r3 r5 r6 r9 r11 r13 r16 b0 b1 b4 b7 b8
theorem t1793 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x401640 h r3 r5 r6 r7 r13 r17 r18)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t1792 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79016 h r3 r5 r7 r10 r12 r13 r16)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1791 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  exact f1x262417 h b0 b4 b8 b18
theorem t1790 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x144040 h r3 r5 r7 r9 r12 r13 r17)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1791 h r2 r3 r5 r6 r7 r9 r12 r13 r20 b0 b1 b4 b17 b19
  · exact t1792 h r2 r3 r5 r6 r7 r9 r12 r13 b0 b1 b4 b17 b19 b20
theorem t1789 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1790 h r2 r3 r5 r6 r7 r9 r12 r13 b0 b1 b4
  · exact t1793 h r2 r3 r5 r6 r7 r9 r13 b0 b1 b4 b12
theorem t1788 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1789 h r2 r3 r5 r6 r7 r9 r13 b0 b1 b4
  · exact t1794 h r2 r3 r5 r6 r9 r13 b0 b1 b4 b7
theorem t1787 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1788 h r2 r3 r5 r6 r9 r13 b0 b1 b4
  · exact t1797 h r2 r3 r5 r6 r9 b0 b1 b4 b13
end A5.App.FQuadSeven
