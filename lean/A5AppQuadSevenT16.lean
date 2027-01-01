import A5AppQuadSevenT15
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1846 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x281876 h r2 r4 r8 r10 r11 r14 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x344420 h r2 r5 r6 r8 r14 r16 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x281008 h r4 r5 r7 r8 r11 r14 r18)
  exact f1x1115264 h b7 b10 b16 b20
theorem t1845 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x395632 h r4 r5 r6 r8 r11 r17 r18)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1846 h r2 r4 r5 r6 r8 r11 r14 r18 b0 b1 b3 b12 b17 b20
  · exact t1847 h r2 r4 r5 r6 r8 r11 r18 b0 b1 b3 b12 b14 b17 b20
theorem t1844 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1845 h r2 r4 r5 r6 r8 r11 r18 b0 b1 b3 b12
  · exact t1848 h r2 r4 r5 r6 r8 r11 b0 b1 b3 b12 b18
theorem t1843 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1844 h r2 r4 r5 r6 r8 r11 b0 b1 b3 b12
  · exact t1849 h r2 r4 r5 r6 r8 b0 b1 b3 b11 b12
theorem t1842 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1089892 h r2 r5 r6 r8 r13 r15 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172400 h r4 r5 r6 r8 r13 r15 r17)
  exact f1x1180288 h b7 b9 b17 b20
theorem t1841 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055524 h r2 r5 r8 r9 r11 r12 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52016 h r4 r5 r8 r9 r11 r14 r15)
  exact f1x540682 h b1 b3 b14 b19
theorem t1840 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x32905 h b0 b3 b7 b15)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1841 h r2 r4 r5 r6 r8 r9 r11 r12 r15 b0 b1 b3 b7
  · exact t1842 h r2 r4 r5 r6 r8 r11 r12 r15 b0 b1 b3 b7 b9
theorem t1839 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x270346 h b1 b3 b13 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x397552 h r4 r5 r6 r7 r12 r17 r18)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1838 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46256 h r4 r5 r7 r10 r12 r13 r15)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1837 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  exact f1x262665 h b0 b3 b9 b18
theorem t1836 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x143792 h r4 r5 r7 r8 r12 r13 r17)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1837 h r2 r4 r5 r6 r7 r8 r12 r13 r19 b0 b1 b3 b17 b20
  · exact t1838 h r2 r4 r5 r6 r7 r8 r12 r13 b0 b1 b3 b17 b19 b20
theorem t1835 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1836 h r2 r4 r5 r6 r7 r8 r12 r13 b0 b1 b3
  · exact t1839 h r2 r4 r5 r6 r7 r8 r12 b0 b1 b3 b13
end A5.App.FQuadSeven
