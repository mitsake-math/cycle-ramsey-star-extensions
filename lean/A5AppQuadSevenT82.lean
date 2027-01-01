import A5AppQuadSevenT81
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1054 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1055 h r1 r3 r4 r5 r6 r7 r9 r10 r15 r16 b0 b2 b11 b17
  · exact t1056 h r1 r3 r4 r5 r6 r7 r9 r10 r15 b0 b2 b11 b16 b17
theorem t1053 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084008 h r3 r5 r6 r9 r11 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52760 h r3 r4 r9 r10 r11 r14 r15)
  exact f1x811008 h b13 b14 b18 b19
theorem t1052 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1053 h r1 r3 r4 r5 r6 r7 r9 r10 r11 r15 b0 b2 b17
  · exact t1054 h r1 r3 r4 r5 r6 r7 r9 r10 r15 b0 b2 b11 b17
theorem t1051 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x180824 h r3 r4 r6 r9 r14 r15 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x168560 h r4 r5 r6 r9 r12 r15 r17)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1050 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1051 h r1 r3 r4 r5 r6 r7 r9 r15 r17 b0 b2
  · exact t1052 h r1 r3 r4 r5 r6 r7 r9 r15 b0 b2 b17
theorem t1049 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1050 h r1 r3 r4 r5 r6 r7 r9 r15 b0 b2
  · exact t1059 h r1 r3 r4 r5 r6 r7 r9 b0 b2 b15
theorem t1048 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1049 h r1 r3 r4 r5 r6 r7 r9 b0 b2
  · exact t1076 h r1 r3 r5 r6 r7 r9 b0 b2 b4
theorem t1047 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x21760 h b8 b10 b12 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1098378 h r1 r3 r7 r9 r14 r15 r20)
  exact f1x823552 h b8 b12 b15 b18 b19
theorem t1046 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r20:R 5 6) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1184332 h r2 r3 r6 r9 r12 r17 r20)
  exact f1x165120 h b8 b10 b15 b17
theorem t1045 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1312000 h b8 b10 b18 b20)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1046 h r1 r2 r3 r4 r5 r6 r7 r9 r12 r20 b0 b8 b10 b18 b19
  · exact t1047 h r1 r2 r3 r4 r5 r6 r7 r9 r20 b0 b8 b10 b12 b18 b19
theorem t1044 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  exact f1x1721344 h b10 b14 b17 b19 b20
theorem t1043 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  exact f1x165120 h b8 b10 b15 b17
end A5.App.FQuadSeven
