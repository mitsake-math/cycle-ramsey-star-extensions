import A5AppQuadSevenT80
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1066 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1065 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1064 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1065 h r1 r3 r4 r5 r6 r7 r8 r9 r12 r17 b0 b2 b11 b15 b16
  · exact t1066 h r1 r3 r4 r5 r6 r7 r8 r9 r17 b0 b2 b11 b12 b15 b16
theorem t1063 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  exact f1x575488 h b11 b14 b15 b19
theorem t1062 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1063 h r1 r3 r4 r5 r6 r7 r8 r9 r16 r17 b0 b2 b11 b15
  · exact t1064 h r1 r3 r4 r5 r6 r7 r8 r9 r17 b0 b2 b11 b15 b16
theorem t1061 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142120 h r3 r5 r8 r9 r11 r13 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x395880 h r3 r5 r6 r9 r11 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1060 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1061 h r1 r3 r4 r5 r6 r7 r8 r9 r11 r17 b0 b2 b15
  · exact t1062 h r1 r3 r4 r5 r6 r7 r8 r9 r17 b0 b2 b11 b15
theorem t1059 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1060 h r1 r3 r4 r5 r6 r7 r8 r9 r17 b0 b2 b15
  · exact t1067 h r1 r3 r4 r5 r6 r7 r8 r9 b0 b2 b15 b17
theorem t1058 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1189888 h b11 b13 b17 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1057 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565922 h r1 r5 r7 r9 r13 r15 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t1056 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1057 h r1 r3 r4 r5 r6 r7 r9 r10 r13 r15 b0 b2 b11 b16 b17
  · exact t1058 h r1 r3 r4 r5 r6 r7 r9 r10 r15 b0 b2 b11 b13 b16 b17
theorem t1055 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  exact f1x661504 h b11 b12 b17 b19
end A5.App.FQuadSeven
