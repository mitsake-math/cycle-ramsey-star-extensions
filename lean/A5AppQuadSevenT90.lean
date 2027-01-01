import A5AppQuadSevenT89
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t958 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b20:B 5 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t959 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 r17 b0 b20
  · exact t960 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b17 b20
theorem t957 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b20:B 5 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t958 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b20
  · exact t969 h r1 r2 r3 r4 r5 r6 r7 r8 r9 b0 b14 b20
theorem t956 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b20:B 5 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t957 h r1 r2 r3 r4 r5 r6 r7 r8 r9 b0 b20
  · exact t992 h r1 r2 r3 r5 r6 r7 r8 r9 b0 b4 b20
theorem t955 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t954 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t953 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t954 h r1 r2 r3 r5 r6 r7 r8 r9 r11 r20 b0 b4 b13 b16 b18
  · exact t955 h r1 r2 r3 r5 r6 r7 r8 r9 r20 b0 b4 b11 b13 b16 b18
theorem t952 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r18:R 4 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  exact f1x221184 h b13 b14 b16 b17
theorem t951 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t952 h r1 r2 r3 r5 r6 r7 r8 r9 r18 r20 b0 b4 b13 b16
  · exact t953 h r1 r2 r3 r5 r6 r7 r8 r9 r20 b0 b4 b13 b16 b18
theorem t950 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r16:R 3 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  exact f1x575488 h b11 b14 b15 b19
theorem t949 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t950 h r1 r2 r3 r5 r6 r7 r8 r9 r16 r20 b0 b4 b13
  · exact t951 h r1 r2 r3 r5 r6 r7 r8 r9 r20 b0 b4 b13 b16
theorem t948 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1089892 h r2 r5 r6 r8 r13 r15 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1059240 h r3 r5 r7 r8 r11 r13 r20)
  exact f1x661504 h b11 b12 b17 b19
theorem t947 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t948 h r1 r2 r3 r5 r6 r7 r8 r9 r13 r20 b0 b4
  · exact t949 h r1 r2 r3 r5 r6 r7 r8 r9 r20 b0 b4 b13
end A5.App.FQuadSeven
