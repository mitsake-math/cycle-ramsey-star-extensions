import A5AppQuadSevenT85
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1006 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1384464 h b4 b13 b16 b18 b20)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1007 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r11 r18 b0 b4 b13 b16 b20
  · exact t1008 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r18 b0 b4 b11 b13 b16 b20
theorem t1005 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1331200 h b12 b14 b18 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x116234 h r1 r3 r9 r10 r14 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1004 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1003 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1004 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r12 r16 b0 b4 b13 b18 b20
  · exact t1005 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r16 b0 b4 b12 b13 b18 b20
theorem t1002 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1001 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1002 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r16 r18 b0 b4 b13 b20
  · exact t1003 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r16 b0 b4 b13 b18 b20
theorem t1000 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1001 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r16 b0 b4 b13 b20
  · exact t1006 h r1 r2 r3 r5 r6 r7 r8 r9 r10 b0 b4 b13 b16 b20
theorem t999 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1474560 h b15 b17 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t998 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565922 h r1 r5 r7 r9 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172834 h r1 r5 r8 r9 r13 r15 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t997 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t998 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r13 r15 b0 b4 b16 b18 b20
  · exact t999 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r13 b0 b4 b15 b16 b18 b20
theorem t996 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t995 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t996 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r13 r18 b0 b4 b16 b20
  · exact t997 h r1 r2 r3 r5 r6 r7 r8 r9 r10 r13 b0 b4 b16 b18 b20
end A5.App.FQuadSeven
