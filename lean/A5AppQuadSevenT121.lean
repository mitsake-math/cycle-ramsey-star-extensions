import A5AppQuadSevenT120
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t586 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725507 h r0 r1 r9 r12 r16 r17 r19)
  exact f1x819464 h b3 b8 b15 b18 b19
theorem t585 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  exact f1x1573632 h b8 b9 b19 b20
theorem t584 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t585 h r0 r2 r6 r12 r14 r16 r17 r18 b7 b8 b11 b15
  · exact t586 h r0 r2 r6 r12 r14 r16 r17 b7 b8 b11 b15 b18
theorem t583 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x86820 h r2 r5 r8 r9 r12 r14 r16)
  exact f1x1310760 h b3 b5 b18 b20
theorem t582 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b20:B 5 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x418053 h r0 r2 r8 r13 r14 r17 r18)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  exact f1x10880 h b7 b9 b11 b13
theorem t581 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1134853 h r0 r2 r8 r12 r14 r16 r20)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t582 h r0 r2 r8 r12 r14 r16 r17 r18 b4 b7 b11 b15 b20
  · exact t583 h r0 r2 r8 r12 r14 r16 r17 b4 b7 b11 b15 b18 b20
theorem t580 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t581 h r0 r2 r8 r12 r14 r16 r17 b7 b11 b15
  · exact t584 h r0 r2 r12 r14 r16 r17 b7 b8 b11 b15
theorem t579 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x819464 h b3 b8 b15 b18 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  exact f1x1310760 h b3 b5 b18 b20
theorem t578 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  exact f1x1310760 h b3 b5 b18 b20
theorem t577 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t578 h r0 r1 r2 r7 r8 r12 r13 r14 r16 r17 b3 b11 b15 b18
  · exact t579 h r0 r1 r2 r7 r12 r13 r14 r16 r17 b3 b8 b11 b15 b18
theorem t576 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x614537 h r0 r3 r7 r13 r14 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x209929 h r0 r3 r10 r12 r13 r16 r17)
  exact f1x787968 h b9 b10 b18 b19
theorem t575 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x305152 h b11 b13 b15 b18)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t576 h r0 r2 r3 r7 r12 r13 r14 r16 r17 b11 b15 b18
  · exact t577 h r0 r2 r7 r12 r13 r14 r16 r17 b3 b11 b15 b18
end A5.App.FQuadSeven
