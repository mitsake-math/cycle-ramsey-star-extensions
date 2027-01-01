import A5AppQuadSevenT74
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1138 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1139 h r1 r3 r5 r7 r9 r10 r11 b0 b6 b8 b12
  · exact t1142 h r1 r3 r5 r7 r9 r10 b0 b6 b8 b11 b12
theorem t1137 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x35136 h b6 b8 b11 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1136 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t1135 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1134 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1135 h r1 r3 r5 r7 r9 r10 r11 r12 r18 b0 b6 b8 b16 b20
  · exact t1136 h r1 r3 r5 r7 r9 r10 r11 r12 b0 b6 b8 b16 b18 b20
theorem t1133 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1134 h r1 r3 r5 r7 r9 r10 r11 r12 b0 b6 b8
  · exact t1137 h r1 r3 r5 r7 r9 r10 r12 b0 b6 b8 b11
theorem t1132 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1133 h r1 r3 r5 r7 r9 r10 r12 b0 b6 b8
  · exact t1138 h r1 r3 r5 r7 r9 r10 b0 b6 b8 b12
theorem t1131 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1132 h r1 r3 r5 r7 r9 r10 b0 b6 b8
  · exact t1145 h r1 r3 r5 r7 r9 b0 b6 b8 b10
theorem t1130 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1057856 h b6 b10 b13 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  exact f1x30784 h b6 b11 b12 b13 b14
theorem t1129 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x172834 h r1 r5 r8 r9 r13 r15 r17)
  exact f1x575488 h b11 b14 b15 b19
theorem t1128 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1129 h r1 r2 r3 r5 r7 r8 r9 r13 r17 b0 b6 b10 b11 b14
  · exact t1130 h r1 r2 r3 r5 r7 r8 r9 r17 b0 b6 b10 b11 b13 b14
theorem t1127 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1057856 h b6 b10 b13 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x534960 h r4 r5 r7 r8 r11 r13 r19)
  exact f1x1721344 h b10 b14 b17 b19 b20
end A5.App.FQuadSeven
