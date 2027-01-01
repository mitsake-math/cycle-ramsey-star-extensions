import A5AppQuadSevenT77
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1102 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1103 h r1 r2 r3 r5 r7 r8 r9 r10 r12 r13 b0 b6 b11
  · exact t1104 h r1 r2 r3 r5 r7 r8 r9 r10 r13 b0 b6 b11 b12
theorem t1101 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1102 h r1 r2 r3 r5 r7 r8 r9 r10 r13 b0 b6 b11
  · exact t1109 h r1 r2 r3 r5 r7 r8 r9 r10 b0 b6 b11 b13
theorem t1100 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1331200 h b12 b14 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t1099 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1098 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1099 h r1 r3 r4 r5 r7 r8 r9 r10 r11 r18 b0 b6 b12 b13 b14
  · exact t1100 h r1 r3 r4 r5 r7 r8 r9 r10 r11 b0 b6 b12 b13 b14 b18
theorem t1097 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067416 h r3 r4 r7 r8 r11 r14 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x52760 h r3 r4 r9 r10 r11 r14 r15)
  exact f1x110592 h b12 b13 b15 b16
theorem t1096 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1097 h r1 r3 r4 r5 r7 r8 r9 r10 r11 r14 b0 b6 b12 b13
  · exact t1098 h r1 r3 r4 r5 r7 r8 r9 r10 r11 b0 b6 b12 b13 b14
theorem t1095 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x269488 h r4 r5 r7 r10 r11 r12 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t1094 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1095 h r1 r3 r4 r5 r7 r8 r9 r10 r11 r12 b0 b6 b13
  · exact t1096 h r1 r3 r4 r5 r7 r8 r9 r10 r11 b0 b6 b12 b13
theorem t1093 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1092 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1093 h r1 r3 r5 r7 r8 r9 r10 r11 r13 b0 b6
  · exact t1094 h r1 r3 r5 r7 r8 r9 r10 r11 b0 b6 b13
theorem t1091 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1092 h r1 r3 r5 r7 r8 r9 r10 r11 b0 b6
  · exact t1101 h r1 r3 r5 r7 r8 r9 r10 b0 b6 b11
end A5.App.FQuadSeven
