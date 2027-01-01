import A5AppQuadSevenT90
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t946 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t945 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r20:R 5 6) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1055524 h r2 r5 r8 r9 r11 r12 r20)
  exact f1x184320 h b12 b14 b15 b17
theorem t944 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t945 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r11 r20 b0 b10 b14 b17 b19
  · exact t946 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r20 b0 b10 b11 b14 b17 b19
theorem t943 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t942 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r20:R 5 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t941 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t942 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r20 b0 b14 b17 b19
  · exact t943 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r20 b0 b11 b14 b17 b19
theorem t940 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t941 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r20 b0 b14 b17 b19
  · exact t944 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r20 b0 b10 b14 b17 b19
theorem t939 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (r20:R 5 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  exact f1x184320 h b12 b14 b15 b17
theorem t938 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t939 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r19 r20 b0 b14 b17
  · exact t940 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r20 b0 b14 b17 b19
theorem t937 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (r20:R 5 6) (b0:B 0 1) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  exact f1x305152 h b11 b13 b15 b18
theorem t936 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t937 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r17 r20 b0 b14
  · exact t938 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r20 b0 b14 b17
theorem t935 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1098378 h r1 r3 r7 r9 r14 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1069460 h r2 r4 r7 r8 r12 r14 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  exact f1x333824 h b11 b12 b16 b18
end A5.App.FQuadSeven
