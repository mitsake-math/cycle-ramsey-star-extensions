import A5AppQuadSevenT124
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t538 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t539 h r0 r2 r3 r6 r12 r13 r14 r15 r16 r17 b1 b5 b11
  · exact t540 h r0 r2 r6 r12 r13 r14 r15 r16 r17 b1 b3 b5 b11
theorem t537 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  exact f1x1573632 h b8 b9 b19 b20
theorem t536 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t537 h r0 r2 r5 r6 r12 r13 r14 r15 r16 b1 b11
  · exact t538 h r0 r2 r6 r12 r13 r14 r15 r16 b1 b5 b11
theorem t535 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t536 h r0 r2 r6 r12 r13 r14 r15 r16 b1 b11
  · exact t545 h r0 r2 r6 r12 r14 r15 r16 b1 b11 b13
theorem t534 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t535 h r0 r2 r6 r12 r14 r15 r16 b1 b11
  · exact t552 h r0 r6 r12 r14 r15 r16 b1 b2 b11
theorem t533 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t534 h r0 r6 r12 r14 r15 r16 b1 b11
  · exact t559 h r0 r12 r14 r15 r16 b1 b6 b11
theorem t532 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x10880 h b7 b9 b11 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  exact f1x1180288 h b7 b9 b17 b20
theorem t531 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1152003 h r0 r1 r10 r12 r15 r16 r20)
  exact f1x1179668 h b2 b4 b17 b20
theorem t530 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t531 h r0 r1 r10 r12 r14 r15 r16 b2 b7 b11 b17
  · exact t532 h r0 r1 r12 r14 r15 r16 b2 b7 b10 b11 b17
theorem t529 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1180288 h b7 b9 b17 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  exact f1x1704992 h b5 b10 b17 b19 b20
theorem t528 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r20:R 5 6) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1163337 h r0 r3 r6 r14 r15 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1134853 h r0 r2 r8 r12 r14 r16 r20)
  exact f1x1320 h b3 b5 b8 b10
theorem t527 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t528 h r0 r1 r2 r6 r12 r14 r15 r16 r20 b7 b10 b11 b17
  · exact t529 h r0 r1 r2 r6 r12 r14 r15 r16 b7 b10 b11 b17 b20
end A5.App.FQuadSeven
