import A5AppQuadSevenT75
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1126 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r20:R 5 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t1125 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1126 h r1 r3 r5 r7 r8 r9 r11 r20 b0 b6 b10 b14
  · exact t1127 h r1 r3 r5 r7 r8 r9 r11 b0 b6 b10 b14 b20
theorem t1124 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1125 h r1 r3 r5 r7 r8 r9 r11 b0 b6 b10 b14
  · exact t1128 h r1 r3 r5 r7 r8 r9 b0 b6 b10 b11 b14
theorem t1123 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x156428 h r2 r3 r8 r9 r13 r14 r17)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  exact f1x305152 h b11 b13 b15 b18
theorem t1122 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x543384 h r3 r4 r7 r9 r11 r14 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x52016 h r4 r5 r8 r9 r11 r14 r15)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1121 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1120 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x84776 h r3 r5 r8 r9 r11 r14 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x281256 h r3 r5 r7 r9 r11 r14 r18)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1121 h r1 r3 r5 r7 r8 r9 r11 r14 r20 b0 b6 b10 b16 b18
  · exact t1122 h r1 r3 r5 r7 r8 r9 r11 r14 b0 b6 b10 b16 b18 b20
theorem t1119 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1120 h r1 r3 r5 r7 r8 r9 r11 r14 b0 b6 b10
  · exact t1123 h r1 r3 r5 r7 r8 r9 r14 b0 b6 b10 b11
theorem t1118 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1119 h r1 r3 r5 r7 r8 r9 r14 b0 b6 b10
  · exact t1124 h r1 r3 r5 r7 r8 r9 b0 b6 b10 b14
theorem t1117 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  exact f1x110592 h b12 b13 b15 b16
theorem t1116 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  exact f1x333824 h b11 b12 b16 b18
theorem t1115 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x30784 h b6 b11 b12 b13 b14)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1116 h r1 r2 r3 r4 r5 r7 r8 r9 r10 r14 r15 b0 b6 b11 b12 b13
  · exact t1117 h r1 r2 r3 r4 r5 r7 r8 r9 r10 r14 b0 b6 b11 b12 b13 b15
end A5.App.FQuadSeven
