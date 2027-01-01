import A5AppQuadSevenT05
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1966 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x592240 h r4 r5 r6 r8 r11 r16 r19)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1967 h r3 r4 r5 r6 r8 r10 r11 r16 b0 b1 b2 b7 b19 b20
  · exact t1968 h r3 r4 r5 r6 r8 r11 r16 b0 b1 b2 b7 b10 b19 b20
theorem t1965 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1966 h r3 r4 r5 r6 r8 r11 r16 b0 b1 b2 b7
  · exact t1969 h r3 r4 r5 r6 r8 r11 b0 b1 b2 b7 b16
theorem t1964 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1965 h r3 r4 r5 r6 r8 r11 b0 b1 b2 b7
  · exact t1970 h r3 r4 r5 r6 r11 b0 b1 b2 b7 b8
theorem t1963 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x115304 h r3 r5 r6 r9 r14 r15 r16)
  exact f1x30722 h b1 b11 b12 b13 b14
theorem t1962 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1089768 h r3 r5 r6 r7 r13 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172400 h r4 r5 r6 r8 r13 r15 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t1961 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x36870 h b1 b2 b12 b15)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1962 h r3 r4 r5 r6 r7 r8 r13 r15 b0 b1 b2 b11 b12
  · exact t1963 h r3 r4 r5 r6 r7 r8 r15 b0 b1 b2 b11 b12 b13
theorem t1960 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x144040 h r3 r5 r7 r9 r12 r13 r17)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46256 h r4 r5 r7 r10 r12 r13 r15)
  exact f1x231428 h b2 b11 b15 b16 b17
theorem t1959 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201816 h r3 r4 r6 r10 r12 r16 r17)
  exact f1x147462 h b1 b2 b14 b17
theorem t1958 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x87192 h r3 r4 r7 r10 r12 r14 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x344296 h r3 r5 r6 r7 r14 r16 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x86448 h r4 r5 r7 r8 r12 r14 r16)
  exact f1x1312000 h b8 b10 b18 b20
theorem t1957 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118440 h r3 r5 r6 r7 r12 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x594160 h r4 r5 r6 r7 r12 r16 r19)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1958 h r3 r4 r5 r6 r7 r12 r14 r16 b0 b1 b2 b11 b19 b20
  · exact t1959 h r3 r4 r5 r6 r7 r12 r16 b0 b1 b2 b11 b14 b19 b20
theorem t1956 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1957 h r3 r4 r5 r6 r7 r12 r16 b0 b1 b2 b11
  · exact t1960 h r3 r4 r5 r6 r7 r12 b0 b1 b2 b11 b16
theorem t1955 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1956 h r3 r4 r5 r6 r7 r12 b0 b1 b2 b11
  · exact t1961 h r3 r4 r5 r6 r7 b0 b1 b2 b11 b12
end A5.App.FQuadSeven
