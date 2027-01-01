import A5AppQuadSevenT122
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t562 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x603141 h r0 r2 r10 r12 r13 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1094661 h r0 r2 r10 r12 r13 r15 r20)
  exact f1x1572888 h b3 b4 b19 b20
theorem t561 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t562 h r0 r2 r10 r12 r13 r14 r15 r16 b1 b6 b11
  · exact t563 h r0 r2 r12 r13 r14 r15 r16 b1 b6 b10 b11
theorem t560 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t561 h r0 r2 r12 r13 r14 r15 r16 b1 b6 b11
  · exact t564 h r0 r12 r13 r14 r15 r16 b1 b2 b6 b11
theorem t559 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t560 h r0 r12 r13 r14 r15 r16 b1 b6 b11
  · exact t567 h r0 r12 r14 r15 r16 b1 b6 b11 b13
theorem t558 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x62 h b1 b2 b3 b4 b5)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t557 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  exact f1x1573632 h b8 b9 b19 b20
theorem t556 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t557 h r0 r5 r6 r12 r13 r14 r15 r16 b1 b2 b4 b11
  · exact t558 h r0 r6 r12 r13 r14 r15 r16 b1 b2 b4 b5 b11
theorem t555 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b11:B 2 3) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  exact f1x1312000 h b8 b10 b18 b20
theorem t554 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b10:B 1 6) (b11:B 2 3) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x115056 h r4 r5 r6 r8 r14 r15 r16)
  exact f1x1573632 h b8 b9 b19 b20
theorem t553 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t554 h r0 r4 r5 r6 r12 r14 r15 r16 b1 b2 b10 b11 b19
  · exact t555 h r0 r4 r6 r12 r14 r15 r16 b1 b2 b5 b10 b11 b19
theorem t552 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t553 h r0 r4 r6 r12 r14 r15 r16 b1 b2 b11
  · exact t556 h r0 r6 r12 r14 r15 r16 b1 b2 b4 b11
theorem t551 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1056802 h b1 b5 b13 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  exact f1x1319440 h b4 b9 b13 b18 b20
end A5.App.FQuadSeven
