import A5AppQuadSevenT113
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t670 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t671 h r0 r1 r2 r10 r12 r16 r19 b5 b11 b14 b17
  · exact t672 h r0 r1 r2 r10 r12 r16 b5 b11 b14 b17 b19
theorem t669 (r0:R 0 1) (r12:R 2 4) (r16:R 3 5) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t670 h r0 r1 r2 r10 r12 r16 b5 b11 b14 b17
  · exact t673 h r0 r1 r2 r12 r16 b5 b10 b11 b14 b17
theorem t668 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1189888 h b11 b13 b17 b20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x26690 h b1 b6 b11 b13 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642627 h r0 r1 r7 r12 r16 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1152003 h r0 r1 r10 r12 r15 r16 r20)
  exact f1x575488 h b11 b14 b15 b19
theorem t667 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x79016 h r3 r5 r7 r10 r12 r13 r16)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x540682 h b1 b3 b14 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  exact f1x540992 h b6 b8 b14 b19
theorem t666 (r0:R 0 1) (r5:R 0 6) (r12:R 2 4) (r16:R 3 5) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x134208 h b6 b10 b11 b17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x147648 h b6 b7 b14 b17)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t667 h r0 r5 r7 r10 r12 r13 r16 b6 b11 b14 b17
  · exact t668 h r0 r5 r7 r10 r12 r16 b6 b11 b13 b14 b17
theorem t665 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1189888 h b11 b13 b17 b20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1721344 h b10 b14 b17 b19 b20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x107624 h r3 r5 r6 r10 r13 r15 r16)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x103536 h r4 r5 r6 r10 r12 r15 r16)
  exact f1x1572888 h b3 b4 b19 b20
theorem t664 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x19584 h b7 b10 b11 b14)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x166020 h b2 b7 b11 b15 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1151073 h r0 r5 r6 r12 r15 r16 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  exact f1x1189888 h b11 b13 b17 b20
theorem t663 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1642627 h r0 r1 r7 r12 r16 r19 r20)
  exact f1x1189888 h b11 b13 b17 b20
theorem t662 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t663 h r0 r1 r5 r6 r7 r12 r16 r19 b2 b11 b14 b17
  · exact t664 h r0 r1 r5 r6 r12 r16 r19 b2 b7 b11 b14 b17
theorem t661 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x594532 h r2 r5 r6 r9 r12 r16 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1180288 h b7 b9 b17 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  exact f1x1189888 h b11 b13 b17 b20
theorem t660 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t661 h r0 r2 r5 r6 r12 r16 r19 b11 b14 b17
  · exact t662 h r0 r5 r6 r12 r16 r19 b2 b11 b14 b17
theorem t659 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t660 h r0 r5 r6 r12 r16 r19 b11 b14 b17
  · exact t665 h r0 r5 r6 r12 r16 b11 b14 b17 b19
end A5.App.FQuadSeven
