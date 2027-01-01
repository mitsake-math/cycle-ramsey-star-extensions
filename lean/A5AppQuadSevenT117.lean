import A5AppQuadSevenT116
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t634 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b8:B 1 4) (b11:B 2 3) (b14:B 2 6) (b18:B 4 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  exact f1x34826 h b1 b3 b11 b15
theorem t633 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t634 h r0 r5 r6 r12 r13 r16 r17 r19 b1 b8 b11 b14 b18
  · exact t635 h r0 r5 r6 r12 r13 r16 r17 b1 b8 b11 b14 b18 b19
theorem t632 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t633 h r0 r5 r6 r12 r13 r16 r17 b1 b11 b14
  · exact t636 h r0 r6 r12 r13 r16 r17 b1 b5 b11 b14
theorem t631 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t632 h r0 r6 r12 r13 r16 r17 b1 b11 b14
  · exact t639 h r0 r12 r13 r16 r17 b1 b6 b11 b14
theorem t630 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  exact f1x1590304 h b5 b10 b14 b19 b20
theorem t629 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1642627 h r0 r1 r7 r12 r16 r19 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x667793 h r0 r4 r7 r12 r13 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  exact f1x1312000 h b8 b10 b18 b20
theorem t628 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t629 h r0 r1 r7 r12 r13 r16 r17 r19 b6 b10 b11 b14
  · exact t630 h r0 r1 r7 r12 r13 r16 r17 b6 b10 b11 b14 b19
theorem t627 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  exact f1x786480 h b4 b5 b18 b19
theorem t626 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b3:B 0 4) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) (b18:B 4 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x725507 h r0 r1 r9 r12 r16 r17 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x603141 h r0 r2 r10 r12 r13 r16 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x631811 h r0 r1 r10 r13 r15 r16 r19)
  exact f1x35136 h b6 b8 b11 b15
theorem t625 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x209929 h r0 r3 r10 r12 r13 r16 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x463875 h r0 r1 r10 r12 r16 r17 r18)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t626 h r0 r1 r10 r12 r13 r16 r17 r19 b3 b6 b11 b14 b18
  · exact t627 h r0 r1 r10 r12 r13 r16 r17 b3 b6 b11 b14 b18 b19
theorem t624 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t625 h r0 r1 r10 r12 r13 r16 r17 b6 b11 b14
  · exact t628 h r0 r1 r12 r13 r16 r17 b6 b10 b11 b14
theorem t623 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b5:B 0 6) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1590304 h b5 b10 b14 b19 b20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  exact f1x786480 h b4 b5 b18 b19
end A5.App.FQuadSeven
