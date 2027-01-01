import A5AppQuadSevenT115
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t646 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r20:R 5 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1216593 h r0 r4 r6 r12 r15 r17 r20)
  exact f1x24624 h b4 b5 b13 b14
theorem t645 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (r20:R 5 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t646 h r0 r1 r6 r12 r15 r16 r17 r20 b11 b13 b14
  · exact t647 h r0 r1 r6 r12 r16 r17 r20 b11 b13 b14 b15
theorem t644 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t645 h r0 r1 r6 r12 r16 r17 r20 b11 b13 b14
  · exact t648 h r0 r1 r6 r12 r16 r17 b11 b13 b14 b20
theorem t643 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t644 h r0 r1 r6 r12 r16 r17 b11 b13 b14
  · exact t651 h r0 r1 r12 r16 r17 b6 b11 b13 b14
theorem t642 (r0:R 0 1) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t643 h r0 r1 r12 r16 r17 b11 b13 b14
  · exact t654 h r0 r12 r16 r17 b1 b11 b13 b14
theorem t641 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x209929 h r0 r3 r10 r12 r13 r16 r17)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x34826 h b1 b3 b11 b15)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  exact f1x1064978 h b1 b4 b14 b20
theorem t640 (r0:R 0 1) (r5:R 0 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x209185 h r0 r5 r8 r12 r13 r16 r17)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x209929 h r0 r3 r10 r12 r13 r16 r17)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x35136 h b6 b8 b11 b15)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  exact f1x1065536 h b6 b9 b14 b20
theorem t639 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t640 h r0 r5 r12 r13 r16 r17 b1 b6 b11 b14
  · exact t641 h r0 r12 r13 r16 r17 b1 b5 b6 b11 b14
theorem t638 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x209929 h r0 r3 r10 r12 r13 r16 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192073 h r0 r3 r7 r12 r13 r17 r20)
  exact f1x1590304 h b5 b10 b14 b19 b20
theorem t637 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  exact f1x1064978 h b1 b4 b14 b20
theorem t636 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t637 h r0 r2 r6 r12 r13 r16 r17 r19 b1 b5 b11 b14
  · exact t638 h r0 r2 r6 r12 r13 r16 r17 b1 b5 b11 b14 b19
theorem t635 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b8:B 1 4) (b11:B 2 3) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x209929 h r0 r3 r10 r12 r13 r16 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  exact f1x787968 h b9 b10 b18 b19
end A5.App.FQuadSeven
