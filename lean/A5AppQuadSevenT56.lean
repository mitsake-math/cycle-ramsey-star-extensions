import A5AppQuadSevenT55
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1366 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1365 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1366 h r1 r2 r4 r5 r6 r7 r8 r10 r11 r18 b0 b3 b12 b15 b19
  · exact t1367 h r1 r2 r4 r5 r6 r7 r8 r10 r18 b0 b3 b11 b12 b15 b19
theorem t1364 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1363 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1364 h r1 r2 r4 r5 r6 r7 r8 r10 r15 r18 b0 b3 b12 b19
  · exact t1365 h r1 r2 r4 r5 r6 r7 r8 r10 r18 b0 b3 b12 b15 b19
theorem t1362 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t1361 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1362 h r1 r2 r4 r5 r6 r7 r8 r18 r19 b0 b3 b12
  · exact t1363 h r1 r2 r4 r5 r6 r7 r8 r18 b0 b3 b12 b19
theorem t1360 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) (b12:B 2 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1361 h r1 r2 r4 r5 r6 r7 r8 r18 b0 b3 b12
  · exact t1368 h r1 r2 r4 r5 r6 r7 r8 b0 b3 b12 b18
theorem t1359 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1057856 h b6 b10 b13 b20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  exact f1x68160 h b6 b9 b11 b16
theorem t1358 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  exact f1x198144 h b9 b10 b16 b17
theorem t1357 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1358 h r1 r2 r4 r5 r7 r8 r12 r13 r18 r19 b0 b3 b6 b9 b10
  · exact t1359 h r1 r2 r4 r5 r7 r8 r12 r18 r19 b0 b3 b6 b9 b10 b13
theorem t1356 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t1355 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1356 h r1 r2 r4 r5 r6 r7 r8 r12 r18 r19 b0 b3 b9 b10
  · exact t1357 h r1 r2 r4 r5 r7 r8 r12 r18 r19 b0 b3 b6 b9 b10
end A5.App.FQuadSeven
