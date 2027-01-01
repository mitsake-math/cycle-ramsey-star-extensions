import A5AppQuadSevenT112
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t682 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x188689 h r0 r4 r8 r13 r14 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x177169 h r0 r4 r10 r12 r13 r15 r17)
  exact f1x1312000 h b8 b10 b18 b20
theorem t681 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1132544 h b11 b14 b16 b20)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t682 h r0 r2 r4 r7 r12 r13 r14 r15 r17 b11 b16 b20
  · exact t683 h r0 r2 r7 r12 r13 r14 r15 r17 b4 b11 b16 b20
theorem t680 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r20:R 5 6) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1192073 h r0 r3 r7 r12 r13 r17 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1094661 h r0 r2 r10 r12 r13 r15 r20)
  exact f1x1320 h b3 b5 b8 b10
theorem t679 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t680 h r0 r2 r7 r12 r13 r15 r17 r20 b11 b16
  · exact t681 h r0 r2 r7 r12 r13 r15 r17 b11 b16 b20
theorem t678 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t679 h r0 r2 r7 r12 r13 r15 r17 b11 b16
  · exact t686 h r0 r2 r12 r13 r15 r17 b7 b11 b16
theorem t677 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t678 h r0 r2 r12 r13 r15 r17 b11 b16
  · exact t693 h r0 r12 r13 r15 r17 b2 b11 b16
theorem t676 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t677 h r0 r12 r13 r15 r17 b11 b16
  · exact t704 h r0 r12 r13 r17 b11 b15 b16
theorem t675 (r0:R 0 1) (r12:R 2 4) (r17:R 3 6) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t676 h r0 r12 r13 r17 b11 b16
  · exact t719 h r0 r12 r17 b11 b13 b16
theorem t674 (r0:R 0 1) (r12:R 2 4) (b11:B 2 3) (b16:B 3 5) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t675 h r0 r12 r17 b11 b16
  · exact t736 h r0 r12 b11 b16 b17
theorem t673 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r16:R 3 5) (b5:B 0 6) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1197088 h b5 b10 b14 b17 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  exact f1x672800 h b5 b10 b14 b17 b19
theorem t672 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1152003 h r0 r1 r10 r12 r15 r16 r20)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t671 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b5:B 0 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x603141 h r0 r2 r10 r12 r13 r16 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x595462 h r1 r2 r9 r10 r12 r16 r19)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x24624 h b4 b5 b13 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x595090 h r1 r4 r7 r10 r12 r16 r19)
  exact f1x10880 h b7 b9 b11 b13
end A5.App.FQuadSeven
