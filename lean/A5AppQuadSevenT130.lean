import A5AppQuadSevenT129
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t478 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t479 h r0 r1 r2 r7 r12 r13 r14 r15 r16 r17 r18 b6 b8 b9 b10 b11
  · exact t480 h r0 r1 r2 r7 r12 r13 r14 r15 r16 r17 b6 b8 b9 b10 b11 b18
theorem t477 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1312000 h b8 b10 b18 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  exact f1x1584 h b4 b5 b9 b10
theorem t476 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x1573632 h b8 b9 b19 b20
theorem t475 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t476 h r0 r1 r2 r6 r7 r12 r13 r14 r15 r16 r17 r18 b8 b9 b10 b11
  · exact t477 h r0 r1 r2 r6 r7 r12 r13 r14 r15 r16 r17 b8 b9 b10 b11 b18
theorem t474 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t475 h r0 r1 r2 r6 r7 r12 r13 r14 r15 r16 r17 b8 b9 b10 b11
  · exact t478 h r0 r1 r2 r7 r12 r13 r14 r15 r16 r17 b6 b8 b9 b10 b11
theorem t473 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  exact f1x792 h b3 b4 b8 b9
theorem t472 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t473 h r0 r1 r2 r7 r10 r12 r13 r14 r15 r16 r17 b8 b9 b11
  · exact t474 h r0 r1 r2 r7 r12 r13 r14 r15 r16 r17 b8 b9 b10 b11
theorem t471 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b8:B 1 4) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x668165 h r0 r2 r9 r12 r13 r17 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1102341 h r0 r2 r9 r12 r14 r15 r20)
  exact f1x1310760 h b3 b5 b18 b20
theorem t470 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b8:B 1 4) (b11:B 2 3) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t471 h r0 r1 r2 r7 r9 r12 r13 r14 r15 r16 r17 b8 b11
  · exact t472 h r0 r1 r2 r7 r12 r13 r14 r15 r16 r17 b8 b9 b11
theorem t469 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x418053 h r0 r2 r8 r13 r14 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x614661 h r0 r2 r8 r13 r14 r16 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t468 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t469 h r0 r1 r2 r7 r8 r12 r13 r14 r15 r16 r17 b11
  · exact t470 h r0 r1 r2 r7 r12 r13 r14 r15 r16 r17 b8 b11
theorem t467 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t468 h r0 r1 r2 r7 r12 r13 r14 r15 r16 r17 b11
  · exact t481 h r0 r1 r7 r12 r13 r14 r15 r16 r17 b2 b11
end A5.App.FQuadSeven
