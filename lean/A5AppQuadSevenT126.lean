import A5AppQuadSevenT125
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t526 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1152003 h r0 r1 r10 r12 r15 r16 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1180288 h b7 b9 b17 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t525 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t526 h r0 r1 r2 r10 r12 r14 r15 r16 b7 b11 b17
  · exact t527 h r0 r1 r2 r12 r14 r15 r16 b7 b10 b11 b17
theorem t524 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t525 h r0 r1 r2 r12 r14 r15 r16 b7 b11 b17
  · exact t530 h r0 r1 r12 r14 r15 r16 b2 b7 b11 b17
theorem t523 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1704992 h b5 b10 b17 b19 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  exact f1x1312000 h b8 b10 b18 b20
theorem t522 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  exact f1x1572888 h b3 b4 b19 b20
theorem t521 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t522 h r0 r1 r7 r10 r12 r13 r14 r15 r16 b11 b17 b19 b20
  · exact t523 h r0 r1 r7 r12 r13 r14 r15 r16 b10 b11 b17 b19 b20
theorem t520 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x614537 h r0 r3 r7 r13 r14 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x1310760 h b3 b5 b18 b20
theorem t519 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1189888 h b11 b13 b17 b20)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t520 h r0 r1 r7 r12 r13 r14 r15 r16 r19 b11 b17 b20
  · exact t521 h r0 r1 r7 r12 r13 r14 r15 r16 b11 b17 b19 b20
theorem t518 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r20:R 5 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642627 h r0 r1 r7 r12 r16 r19 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1152003 h r0 r1 r10 r12 r15 r16 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  exact f1x1320 h b3 b5 b8 b10
theorem t517 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t518 h r0 r1 r7 r12 r14 r15 r16 r20 b11 b17
  · exact t519 h r0 r1 r7 r12 r14 r15 r16 b11 b17 b20
theorem t516 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t517 h r0 r1 r7 r12 r14 r15 r16 b11 b17
  · exact t524 h r0 r1 r12 r14 r15 r16 b7 b11 b17
theorem t515 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x270656 h b6 b8 b13 b18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  exact f1x1319440 h b4 b9 b13 b18 b20
end A5.App.FQuadSeven
