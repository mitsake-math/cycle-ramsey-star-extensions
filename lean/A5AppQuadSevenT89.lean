import A5AppQuadSevenT88
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t970 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b14:B 2 6) (b20:B 5 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t971 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r17 r19 b0 b14 b20
  · exact t972 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r17 b0 b14 b19 b20
theorem t969 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b14:B 2 6) (b20:B 5 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t970 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r17 b0 b14 b20
  · exact t979 h r1 r2 r3 r4 r5 r6 r7 r8 r9 b0 b14 b17 b20
theorem t968 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b10:B 1 6) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1474560 h b15 b17 b18 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  exact f1x1585152 h b12 b13 b19 b20
theorem t967 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x58148 h r2 r5 r8 r9 r13 r14 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x115304 h r3 r5 r6 r9 r14 r15 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t966 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t967 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 r15 b0 b10 b17 b19 b20
  · exact t968 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b10 b15 b17 b19 b20
theorem t965 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1474560 h b15 b17 b18 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t964 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t963 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t964 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r14 r15 b0 b17 b19 b20
  · exact t965 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r14 b0 b15 b17 b19 b20
theorem t962 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t963 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r14 b0 b17 b19 b20
  · exact t966 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b10 b17 b19 b20
theorem t961 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x606610 h r1 r4 r7 r8 r14 r16 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t960 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t961 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 r19 b0 b17 b20
  · exact t962 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b17 b19 b20
theorem t959 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x152340 h r2 r4 r8 r9 r12 r14 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x156428 h r2 r3 r8 r9 r13 r14 r17)
  exact f1x110592 h b12 b13 b15 b16
end A5.App.FQuadSeven
