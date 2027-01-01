import A5AppQuadSevenT117
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t622 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t621 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t622 h r0 r1 r2 r6 r10 r12 r13 r15 r16 r17 b5 b11 b14 b19
  · exact t623 h r0 r1 r2 r6 r12 r13 r15 r16 r17 b5 b10 b11 b14 b19
theorem t620 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  exact f1x1573632 h b8 b9 b19 b20
theorem t619 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t620 h r0 r1 r5 r6 r12 r13 r15 r16 r17 b11 b14 b19
  · exact t621 h r0 r1 r6 r12 r13 r15 r16 r17 b5 b11 b14 b19
theorem t618 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x725507 h r0 r1 r9 r12 r16 r17 r19)
  exact f1x792 h b3 b4 b8 b9
theorem t617 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t618 h r0 r1 r6 r12 r13 r16 r17 r19 b11 b14
  · exact t619 h r0 r1 r6 r12 r13 r16 r17 b11 b14 b19
theorem t616 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t617 h r0 r1 r6 r12 r13 r16 r17 b11 b14
  · exact t624 h r0 r1 r12 r13 r16 r17 b6 b11 b14
theorem t615 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t616 h r0 r1 r12 r13 r16 r17 b11 b14
  · exact t631 h r0 r12 r13 r16 r17 b1 b11 b14
theorem t614 (r0:R 0 1) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t615 h r0 r12 r13 r16 r17 b11 b14
  · exact t642 h r0 r12 r16 r17 b11 b13 b14
theorem t613 (r0:R 0 1) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t614 h r0 r12 r16 r17 b11 b14
  · exact t657 h r0 r12 r16 b11 b14 b17
theorem t612 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x655372 h b2 b3 b17 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1642627 h r0 r1 r7 r12 r16 r19 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t611 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1179668 h b2 b4 b17 b20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x87192 h r3 r4 r7 r10 r12 r14 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x606424 h r3 r4 r6 r7 r14 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x557092 h b2 b5 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  exact f1x1474560 h b15 b17 b18 b20
end A5.App.FQuadSeven
