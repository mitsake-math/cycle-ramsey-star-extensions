import A5AppQuadSevenT128
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t490 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t491 h r0 r1 r2 r12 r13 r14 r15 r16 r17 b7 b11
  · exact t500 h r0 r1 r12 r13 r14 r15 r16 r17 b2 b7 b11
theorem t489 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1310760 h b3 b5 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t488 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t487 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t488 h r0 r1 r7 r12 r13 r14 r15 r16 r17 r18 b2 b3 b4 b5 b11
  · exact t489 h r0 r1 r7 r12 r13 r14 r15 r16 r17 b2 b3 b4 b5 b11 b18
theorem t486 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t485 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b11:B 2 3) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t486 h r0 r1 r5 r7 r12 r13 r14 r15 r16 r17 b2 b3 b4 b11
  · exact t487 h r0 r1 r7 r12 r13 r14 r15 r16 r17 b2 b3 b4 b5 b11
theorem t484 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  exact f1x1312000 h b8 b10 b18 b20
theorem t483 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t484 h r0 r1 r4 r7 r12 r13 r14 r15 r16 r17 b2 b3 b11
  · exact t485 h r0 r1 r7 r12 r13 r14 r15 r16 r17 b2 b3 b4 b11
theorem t482 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x614537 h r0 r3 r7 r13 r14 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  exact f1x787968 h b9 b10 b18 b19
theorem t481 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t482 h r0 r1 r3 r7 r12 r13 r14 r15 r16 r17 b2 b11
  · exact t483 h r0 r1 r7 r12 r13 r14 r15 r16 r17 b2 b3 b11
theorem t480 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1312000 h b8 b10 b18 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  exact f1x1584 h b4 b5 b9 b10
theorem t479 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x1573632 h b8 b9 b19 b20
end A5.App.FQuadSeven
