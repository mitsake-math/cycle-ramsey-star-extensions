import A5AppQuadSevenT127
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t502 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1984 h b6 b7 b8 b9 b10)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  exact f1x1312000 h b8 b10 b18 b20
theorem t501 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t500 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t501 h r0 r1 r8 r12 r13 r14 r15 r16 r17 b2 b7 b11
  · exact t502 h r0 r1 r12 r13 r14 r15 r16 r17 b2 b7 b8 b11
theorem t499 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1312000 h b8 b10 b18 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  exact f1x1584 h b4 b5 b9 b10
theorem t498 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x1573632 h b8 b9 b19 b20
theorem t497 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1984 h b6 b7 b8 b9 b10)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t498 h r0 r1 r2 r6 r12 r13 r14 r15 r16 r17 r18 b7 b8 b9 b10 b11
  · exact t499 h r0 r1 r2 r6 r12 r13 r14 r15 r16 r17 b7 b8 b9 b10 b11 b18
theorem t496 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  exact f1x792 h b3 b4 b8 b9
theorem t495 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t496 h r0 r1 r2 r10 r12 r13 r14 r15 r16 r17 b7 b8 b9 b11
  · exact t497 h r0 r1 r2 r12 r13 r14 r15 r16 r17 b7 b8 b9 b10 b11
theorem t494 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x668165 h r0 r2 r9 r12 r13 r17 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1102341 h r0 r2 r9 r12 r14 r15 r20)
  exact f1x1310760 h b3 b5 b18 b20
theorem t493 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t494 h r0 r1 r2 r9 r12 r13 r14 r15 r16 r17 b7 b8 b11
  · exact t495 h r0 r1 r2 r12 r13 r14 r15 r16 r17 b7 b8 b9 b11
theorem t492 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x418053 h r0 r2 r8 r13 r14 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x614661 h r0 r2 r8 r13 r14 r16 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t491 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t492 h r0 r1 r2 r8 r12 r13 r14 r15 r16 r17 b7 b11
  · exact t493 h r0 r1 r2 r12 r13 r14 r15 r16 r17 b7 b8 b11
end A5.App.FQuadSeven
