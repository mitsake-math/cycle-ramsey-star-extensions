import A5AppQuadSevenT123
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t550 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r20:R 5 6) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1163337 h r0 r3 r6 r14 r15 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  exact f1x270346 h b1 b3 b13 b18
theorem t549 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t550 h r0 r2 r6 r12 r14 r15 r16 r20 b1 b4 b11 b13
  · exact t551 h r0 r2 r6 r12 r14 r15 r16 b1 b4 b11 b13 b20
theorem t548 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1056802 h b1 b5 b13 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x115056 h r4 r5 r6 r8 r14 r15 r16)
  exact f1x1573632 h b8 b9 b19 b20
theorem t547 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r20:R 5 6) (b1:B 0 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  exact f1x133154 h b1 b5 b11 b17
theorem t546 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t547 h r0 r2 r4 r6 r12 r14 r15 r16 r20 b1 b10 b11 b13 b19
  · exact t548 h r0 r2 r4 r6 r12 r14 r15 r16 b1 b10 b11 b13 b19 b20
theorem t545 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t546 h r0 r2 r4 r6 r12 r14 r15 r16 b1 b11 b13
  · exact t549 h r0 r2 r6 r12 r14 r15 r16 b1 b4 b11 b13
theorem t544 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1310760 h b3 b5 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t543 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t542 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t543 h r0 r2 r6 r12 r13 r14 r15 r16 r17 r18 b1 b3 b4 b5 b11
  · exact t544 h r0 r2 r6 r12 r13 r14 r15 r16 r17 b1 b3 b4 b5 b11 b18
theorem t541 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  exact f1x1310760 h b3 b5 b18 b20
theorem t540 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b11:B 2 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t541 h r0 r2 r4 r6 r12 r13 r14 r15 r16 r17 b1 b3 b5 b11
  · exact t542 h r0 r2 r6 r12 r13 r14 r15 r16 r17 b1 b3 b4 b5 b11
theorem t539 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  exact f1x787968 h b9 b10 b18 b19
end A5.App.FQuadSeven
