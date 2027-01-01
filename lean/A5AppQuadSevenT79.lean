import A5AppQuadSevenT78
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1090 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1091 h r1 r3 r5 r7 r8 r9 r10 b0 b6
  · exact t1118 h r1 r3 r5 r7 r8 r9 b0 b6 b10
theorem t1089 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1090 h r1 r3 r5 r7 r8 r9 b0 b6
  · exact t1131 h r1 r3 r5 r7 r9 b0 b6 b8
theorem t1088 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1179668 h b2 b4 b17 b20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  exact f1x231428 h b2 b11 b15 b16 b17
theorem t1087 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  exact f1x110592 h b12 b13 b15 b16
theorem t1086 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1087 h r1 r3 r5 r6 r7 r8 r9 r17 r18 b0 b2 b4 b15 b16
  · exact t1088 h r1 r3 r5 r6 r7 r8 r9 r18 b0 b2 b4 b15 b16 b17
theorem t1085 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1179668 h b2 b4 b17 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  exact f1x1384464 h b4 b13 b16 b18 b20
theorem t1084 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r20:R 5 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1098378 h r1 r3 r7 r9 r14 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1089768 h r3 r5 r6 r7 r13 r15 r20)
  exact f1x221184 h b13 b14 b16 b17
theorem t1083 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1084 h r1 r3 r5 r6 r7 r9 r15 r20 b0 b2 b4 b16
  · exact t1085 h r1 r3 r5 r6 r7 r9 r15 b0 b2 b4 b16 b20
theorem t1082 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1083 h r1 r3 r5 r6 r7 r9 r15 b0 b2 b4 b16
  · exact t1086 h r1 r3 r5 r6 r7 r9 b0 b2 b4 b15 b16
theorem t1081 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x344296 h r3 r5 r6 r7 r14 r16 r18)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t1080 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b14:B 2 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x107624 h r3 r5 r6 r10 r13 r15 r16)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1079 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r16:R 3 5) (r20:R 5 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  exact f1x262417 h b0 b4 b8 b18
end A5.App.FQuadSeven
