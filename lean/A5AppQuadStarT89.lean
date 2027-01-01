import A5AppQuadStarT88
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t122 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t123 h r4 r5 r10 r13 r15 b17 b19
  · exact t130 h r4 r10 r13 r15 b5 b17 b19
theorem t121 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t122 h r4 r10 r13 r15 b17 b19
  · exact t137 h r4 r10 r13 b15 b17 b19
theorem t120 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x35136 h b6 b8 b11 b15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x11812 h r2 r5 r9 r10 r11 r13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x796708 h r2 r5 r11 r13 r18 r19)
  exact f1x295552 h b7 b9 b15 b18
theorem t119 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x37056 h b6 b7 b12 b15)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x163880 h b3 b5 b15 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x74852 h r2 r5 r6 r10 r13 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x794721 h r0 r5 r6 r13 r18 r19)
  exact f1x328064 h b7 b8 b16 b18
theorem t118 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t119 h r0 r4 r10 r13 r19 b7 b8 b15 b17
  · exact t120 h r4 r10 r13 r19 b0 b7 b8 b15 b17
theorem t117 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b5:B 0 6) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x549137 h r0 r4 r8 r13 r14 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t116 (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x532848 h r4 r5 r6 r8 r13 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x13616 h r4 r5 r8 r10 r12 r13)
  exact f1x37056 h b6 b7 b12 b15
theorem t115 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t116 h r4 r5 r8 r10 r13 r19 b7 b15 b17
  · exact t117 h r4 r8 r10 r13 r19 b5 b7 b15 b17
theorem t114 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t115 h r4 r8 r10 r13 r19 b7 b15 b17
  · exact t118 h r4 r10 r13 r19 b7 b8 b15 b17
theorem t113 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x631872 h r6 r10 r13 r15 r16 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x2179 h b0 b1 b7 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x787538 h r1 r4 r6 r10 r18 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t112 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x623633 h r0 r4 r10 r15 r16 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x795651 h r0 r1 r10 r13 r18 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t111 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t112 h r0 r4 r10 r13 r15 r19 b2 b7 b11 b17
  · exact t113 h r4 r10 r13 r15 r19 b0 b2 b7 b11 b17
end A5.App.FQuadStar
