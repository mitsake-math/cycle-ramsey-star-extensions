import A5AppQuadSevenT65
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1246 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1247 h r1 r2 r3 r4 r6 r7 r8 r10 r13 r20 b0 b9 b16
  · exact t1248 h r1 r2 r3 r4 r6 r7 r8 r10 r20 b0 b9 b13 b16
theorem t1245 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1246 h r1 r2 r3 r4 r6 r7 r8 r10 r20 b0 b9 b16
  · exact t1253 h r1 r2 r3 r4 r6 r7 r8 r10 b0 b9 b16 b20
theorem t1244 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1331200 h b12 b14 b18 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x606610 h r1 r4 r7 r8 r14 r16 r19)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1243 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x595090 h r1 r4 r7 r10 r12 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x87192 h r3 r4 r7 r10 r12 r14 r16)
  exact f1x811008 h b13 b14 b18 b19
theorem t1242 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1243 h r1 r3 r4 r5 r6 r7 r8 r10 r12 r16 b0 b9 b13 b18 b20
  · exact t1244 h r1 r3 r4 r5 r6 r7 r8 r10 r16 b0 b9 b12 b13 b18 b20
theorem t1241 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1240 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1241 h r1 r3 r4 r5 r6 r7 r8 r10 r16 r18 b0 b9 b13 b20
  · exact t1242 h r1 r3 r4 r5 r6 r7 r8 r10 r16 b0 b9 b13 b18 b20
theorem t1239 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x79016 h r3 r5 r7 r10 r12 r13 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t1238 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1239 h r1 r3 r4 r5 r6 r7 r8 r10 r13 r16 b0 b9 b20
  · exact t1240 h r1 r3 r4 r5 r6 r7 r8 r10 r16 b0 b9 b13 b20
theorem t1237 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  exact f1x575488 h b11 b14 b15 b19
theorem t1236 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1237 h r1 r3 r4 r6 r7 r8 r10 r16 r20 b0 b9
  · exact t1238 h r1 r3 r4 r6 r7 r8 r10 r16 b0 b9 b20
theorem t1235 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1236 h r1 r3 r4 r6 r7 r8 r10 r16 b0 b9
  · exact t1245 h r1 r3 r4 r6 r7 r8 r10 b0 b9 b16
end A5.App.FQuadSeven
