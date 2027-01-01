import A5AppQuadSevenT86
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t994 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x91404 h r2 r3 r8 r10 r13 r14 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t993 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b20:B 5 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t994 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r13 r16 b0 b4 b20
  · exact t995 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r13 b0 b4 b16 b20
theorem t992 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b4:B 0 5) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1049617 h b0 b4 b10 b20)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t993 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r13 b0 b4 b20
  · exact t1000 h r1 r2 r3 r5 r6 r7 r8 r9 r10 b0 b4 b13 b20
theorem t991 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x661504 h b11 b12 b17 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  exact f1x1132544 h b11 b14 b16 b20
theorem t990 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x1331200 h b12 b14 b18 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t989 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t988 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t989 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r18 b0 b14 b17 b19 b20
  · exact t990 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 b0 b14 b17 b18 b19 b20
theorem t987 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1721344 h b10 b14 b17 b19 b20)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t988 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 b0 b14 b17 b19 b20
  · exact t991 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 b0 b11 b14 b17 b19 b20
theorem t986 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1132544 h b11 b14 b16 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t985 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x592674 h r1 r5 r8 r9 r11 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x535332 h r2 r5 r8 r9 r11 r13 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t984 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t985 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r11 r19 b0 b10 b14 b17 b20
  · exact t986 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r19 b0 b10 b11 b14 b17 b20
theorem t983 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b0:B 0 1) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1132544 h b11 b14 b16 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  exact f1x1474560 h b15 b17 b18 b20
end A5.App.FQuadSeven
