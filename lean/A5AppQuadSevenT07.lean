import A5AppQuadSevenT06
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1954 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1089768 h r3 r5 r6 r7 r13 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1953 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x53936 h r4 r5 r7 r9 r12 r14 r15)
  exact f1x147462 h b1 b2 b14 b17
theorem t1952 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1953 h r3 r4 r5 r6 r7 r9 r11 r12 r15 b0 b1 b2 b8
  · exact t1954 h r3 r4 r5 r6 r7 r11 r12 r15 b0 b1 b2 b8 b9
theorem t1951 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x592240 h r4 r5 r6 r8 r11 r16 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1950 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1949 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  exact f1x66053 h b0 b2 b9 b16
theorem t1948 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x534960 h r4 r5 r7 r8 r11 r13 r19)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1949 h r3 r4 r5 r6 r7 r8 r11 r13 r17 b0 b1 b2 b19 b20
  · exact t1950 h r3 r4 r5 r6 r7 r8 r11 r13 b0 b1 b2 b17 b19 b20
theorem t1947 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1948 h r3 r4 r5 r6 r7 r8 r11 r13 b0 b1 b2
  · exact t1951 h r3 r4 r5 r6 r7 r8 r11 b0 b1 b2 b13
theorem t1946 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1947 h r3 r4 r5 r6 r7 r8 r11 b0 b1 b2
  · exact t1952 h r3 r4 r5 r6 r7 r11 b0 b1 b2 b8
theorem t1945 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1946 h r3 r4 r5 r6 r7 r11 b0 b1 b2
  · exact t1955 h r3 r4 r5 r6 r7 b0 b1 b2 b11
theorem t1944 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1945 h r3 r4 r5 r6 r7 b0 b1 b2
  · exact t1964 h r3 r4 r5 r6 b0 b1 b2 b7
theorem t1943 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1944 h r3 r4 r5 r6 b0 b1 b2
  · exact t1973 h r3 r4 r6 b0 b1 b2 b5
end A5.App.FQuadSeven
