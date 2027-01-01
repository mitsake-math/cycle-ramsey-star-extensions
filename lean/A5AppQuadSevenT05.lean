import A5AppQuadSevenT04
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1978 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1183960 h r3 r4 r6 r7 r12 r17 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x152216 h r3 r4 r7 r9 r12 r14 r17)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1977 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213336 h r3 r4 r6 r8 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  exact f1x73734 h b1 b2 b13 b16
theorem t1976 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1977 h r3 r4 r6 r7 r8 r14 r17 b0 b1 b2 b5
  · exact t1978 h r3 r4 r6 r7 r14 r17 b0 b1 b2 b5 b8
theorem t1975 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1976 h r3 r4 r6 r7 r14 r17 b0 b1 b2 b5
  · exact t1979 h r3 r4 r6 r7 r17 b0 b1 b2 b5 b14
theorem t1974 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1975 h r3 r4 r6 r7 r17 b0 b1 b2 b5
  · exact t1982 h r3 r4 r6 r17 b0 b1 b2 b5 b7
theorem t1973 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1974 h r3 r4 r6 r17 b0 b1 b2 b5
  · exact t1985 h r3 r4 r6 b0 b1 b2 b5 b17
theorem t1972 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x107624 h r3 r5 r6 r10 r13 r15 r16)
  exact f1x1921 h b0 b7 b8 b9 b10
theorem t1971 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084008 h r3 r5 r6 r9 r11 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t1970 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1971 h r3 r4 r5 r6 r9 r11 r12 r15 b0 b1 b2 b7 b8
  · exact t1972 h r3 r4 r5 r6 r11 r12 r15 b0 b1 b2 b7 b8 b9
theorem t1969 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  exact f1x229508 h b2 b7 b15 b16 b17
theorem t1968 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x213336 h r3 r4 r6 r8 r14 r16 r17)
  exact f1x132101 h b0 b2 b10 b17
theorem t1967 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x330856 h r3 r5 r6 r10 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x73008 h r4 r5 r8 r10 r11 r12 r16)
  exact f1x1331200 h b12 b14 b18 b20
end A5.App.FQuadSeven
