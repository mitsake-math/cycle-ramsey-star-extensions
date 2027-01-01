import A5AppQuadSevenT79
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1078 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x115304 h r3 r5 r6 r9 r14 r15 r16)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1079 h r1 r3 r5 r6 r7 r9 r15 r16 r20 b0 b2 b4 b14 b19
  · exact t1080 h r1 r3 r5 r6 r7 r9 r15 r16 b0 b2 b4 b14 b19 b20
theorem t1077 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1078 h r1 r3 r5 r6 r7 r9 r15 r16 b0 b2 b4
  · exact t1081 h r1 r3 r5 r6 r7 r9 r16 b0 b2 b4 b15
theorem t1076 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1077 h r1 r3 r5 r6 r7 r9 r16 b0 b2 b4
  · exact t1082 h r1 r3 r5 r6 r7 r9 b0 b2 b4 b16
theorem t1075 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1074 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1073 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x231428 h b2 b11 b15 b16 b17)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1074 h r1 r3 r4 r5 r6 r7 r8 r9 r10 r12 r16 b0 b2 b11 b15 b17
  · exact t1075 h r1 r3 r4 r5 r6 r7 r8 r9 r10 r16 b0 b2 b11 b12 b15 b17
theorem t1072 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1474560 h b15 b17 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1071 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1070 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1071 h r1 r3 r4 r5 r6 r7 r8 r9 r10 r11 r18 b0 b2 b15 b16 b17
  · exact t1072 h r1 r3 r4 r5 r6 r7 r8 r9 r10 r11 b0 b2 b15 b16 b17 b18
theorem t1069 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x592674 h r1 r5 r8 r9 r11 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1068 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1069 h r1 r3 r4 r5 r6 r7 r8 r9 r10 r11 r16 b0 b2 b15 b17
  · exact t1070 h r1 r3 r4 r5 r6 r7 r8 r9 r10 r11 b0 b2 b15 b16 b17
theorem t1067 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1068 h r1 r3 r4 r5 r6 r7 r8 r9 r10 r11 b0 b2 b15 b17
  · exact t1073 h r1 r3 r4 r5 r6 r7 r8 r9 r10 b0 b2 b11 b15 b17
end A5.App.FQuadSeven
