import A5AppQuadSevenT76
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1114 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1132544 h b11 b14 b16 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  exact f1x221184 h b13 b14 b16 b17
theorem t1113 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1112 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1113 h r1 r2 r3 r4 r5 r7 r8 r9 r10 r12 r16 b0 b6 b11 b13 b14
  · exact t1114 h r1 r2 r3 r4 r5 r7 r8 r9 r10 r12 b0 b6 b11 b13 b14 b16
theorem t1111 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1069460 h r2 r4 r7 r8 r12 r14 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x54804 h r2 r4 r9 r10 r12 r14 r15)
  exact f1x305152 h b11 b13 b15 b18
theorem t1110 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1111 h r1 r2 r3 r4 r5 r7 r8 r9 r10 r12 r14 b0 b6 b11 b13
  · exact t1112 h r1 r2 r3 r4 r5 r7 r8 r9 r10 r12 b0 b6 b11 b13 b14
theorem t1109 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1110 h r1 r2 r3 r4 r5 r7 r8 r9 r10 r12 b0 b6 b11 b13
  · exact t1115 h r1 r2 r3 r4 r5 r7 r8 r9 r10 b0 b6 b11 b12 b13
theorem t1108 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x575488 h b11 b14 b15 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t1107 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565922 h r1 r5 r7 r9 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172834 h r1 r5 r8 r9 r13 r15 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t1106 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1107 h r1 r2 r3 r5 r7 r8 r9 r10 r13 r15 b0 b6 b11 b12 b14
  · exact t1108 h r1 r2 r3 r5 r7 r8 r9 r10 r13 b0 b6 b11 b12 b14 b15
theorem t1105 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549516 h r2 r3 r7 r9 r13 r14 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x58148 h r2 r5 r8 r9 r13 r14 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x91404 h r2 r3 r8 r10 r13 r14 r16)
  exact f1x333824 h b11 b12 b16 b18
theorem t1104 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1105 h r1 r2 r3 r5 r7 r8 r9 r10 r13 r14 b0 b6 b11 b12
  · exact t1106 h r1 r2 r3 r5 r7 r8 r9 r10 r13 b0 b6 b11 b12 b14
theorem t1103 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  exact f1x1671168 h b15 b16 b19 b20
end A5.App.FQuadSeven
