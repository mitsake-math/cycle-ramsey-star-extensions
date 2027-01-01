import A5AppQuadSevenT10
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1906 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1907 h r2 r3 r5 r8 r9 r10 r11 r13 b0 b1 b6 b7 b18 b19
  · exact t1908 h r2 r5 r8 r9 r10 r11 r13 b0 b1 b3 b6 b7 b18 b19
theorem t1905 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x535332 h r2 r5 r8 r9 r11 r13 r19)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1906 h r2 r5 r8 r9 r10 r11 r13 b0 b1 b6 b7 b19
  · exact t1909 h r2 r5 r8 r9 r11 r13 b0 b1 b6 b7 b10 b19
theorem t1904 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1905 h r2 r5 r8 r9 r11 r13 b0 b1 b6 b7
  · exact t1910 h r2 r5 r8 r11 r13 b0 b1 b6 b7 b9
theorem t1903 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x22594 h b1 b6 b11 b12 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1902 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x266258 h b1 b4 b12 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t1901 (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1902 h r2 r3 r5 r7 r8 r13 r14 b0 b1 b6 b12
  · exact t1903 h r2 r3 r5 r7 r8 r13 b0 b1 b6 b12 b14
theorem t1900 (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1899 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x86448 h r4 r5 r7 r8 r12 r14 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t1898 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537748 h r2 r4 r7 r10 r12 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46256 h r4 r5 r7 r10 r12 r13 r15)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1897 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x143792 h r4 r5 r7 r8 r12 r13 r17)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1898 h r2 r4 r5 r7 r8 r10 r12 r13 b0 b1 b6 b17 b20
  · exact t1899 h r2 r4 r5 r7 r8 r12 r13 b0 b1 b6 b10 b17 b20
theorem t1896 (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1897 h r2 r4 r5 r7 r8 r12 r13 b0 b1 b6 b20
  · exact t1900 h r2 r5 r7 r8 r12 r13 b0 b1 b4 b6 b20
theorem t1895 (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1896 h r2 r5 r7 r8 r12 r13 b0 b1 b6
  · exact t1901 h r2 r5 r7 r8 r13 b0 b1 b6 b12
end A5.App.FQuadSeven
