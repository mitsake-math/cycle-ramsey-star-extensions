import A5AppQuadSevenT70
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1186 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  exact f1x661504 h b11 b12 b17 b19
theorem t1185 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x599178 h r1 r3 r7 r10 r13 r16 r19)
  exact f1x196656 h b4 b5 b16 b17
theorem t1184 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1090698 h r1 r3 r7 r10 r13 r15 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1185 h r1 r2 r3 r7 r9 r10 r13 r19 r20 b0 b4 b5 b12 b15
  · exact t1186 h r1 r2 r3 r7 r9 r10 r13 r20 b0 b4 b5 b12 b15 b19
theorem t1183 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1184 h r1 r2 r3 r7 r9 r10 r13 r20 b0 b4 b5
  · exact t1187 h r1 r2 r3 r7 r9 r10 r20 b0 b4 b5 b13
theorem t1182 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1183 h r1 r2 r3 r7 r9 r10 r20 b0 b4 b5
  · exact t1188 h r1 r2 r3 r7 r9 r10 b0 b4 b5 b20
theorem t1181 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1180 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r20:R 5 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1179 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1720352 h b5 b14 b17 b19 b20)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1180 h r1 r2 r3 r4 r6 r7 r8 r9 r10 r11 r20 b0 b5 b14 b17 b19
  · exact t1181 h r1 r2 r3 r4 r6 r7 r8 r9 r10 r20 b0 b5 b11 b14 b17 b19
theorem t1178 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b12:B 2 4) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1331200 h b12 b14 b18 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1177 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1176 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1177 h r1 r2 r3 r4 r6 r7 r8 r9 r10 r12 r17 b0 b5 b14 b19 b20
  · exact t1178 h r1 r2 r3 r4 r6 r7 r8 r9 r10 r17 b0 b5 b12 b14 b19 b20
theorem t1175 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (r20:R 5 6) (b0:B 0 1) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  exact f1x575488 h b11 b14 b15 b19
end A5.App.FQuadSeven
