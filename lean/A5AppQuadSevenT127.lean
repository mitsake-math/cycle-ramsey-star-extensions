import A5AppQuadSevenT126
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t514 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  exact f1x1573632 h b8 b9 b19 b20
theorem t513 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t514 h r0 r1 r7 r12 r14 r15 r16 r17 r18 b6 b9 b11 b13
  · exact t515 h r0 r1 r7 r12 r14 r15 r16 r17 b6 b9 b11 b13 b18
theorem t512 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x442883 h r0 r1 r9 r14 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1217027 h r0 r1 r9 r12 r15 r17 r20)
  exact f1x1310760 h b3 b5 b18 b20
theorem t511 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t512 h r0 r1 r9 r12 r14 r15 r16 r17 b6 b11 b13
  · exact t513 h r0 r1 r12 r14 r15 r16 r17 b6 b9 b11 b13
theorem t510 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1319440 h b4 b9 b13 b18 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t509 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t508 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b4:B 0 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t509 h r0 r1 r2 r6 r7 r12 r14 r15 r16 r17 r18 b4 b9 b11 b13
  · exact t510 h r0 r1 r2 r6 r7 r12 r14 r15 r16 r17 b4 b9 b11 b13 b18
theorem t507 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t506 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t507 h r0 r1 r2 r6 r9 r12 r14 r15 r16 r17 b4 b11 b13
  · exact t508 h r0 r1 r2 r6 r12 r14 r15 r16 r17 b4 b9 b11 b13
theorem t505 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  exact f1x1312000 h b8 b10 b18 b20
theorem t504 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t505 h r0 r1 r4 r6 r12 r14 r15 r16 r17 b11 b13
  · exact t506 h r0 r1 r6 r12 r14 r15 r16 r17 b4 b11 b13
theorem t503 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t504 h r0 r1 r6 r12 r14 r15 r16 r17 b11 b13
  · exact t511 h r0 r1 r12 r14 r15 r16 r17 b6 b11 b13
end A5.App.FQuadSeven
