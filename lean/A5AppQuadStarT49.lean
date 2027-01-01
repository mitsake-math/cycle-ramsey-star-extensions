import A5AppQuadStarT48
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t602 (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t603 h r1 r5 r9 r13 r16 r17 r18 b0 b4 b10
  · exact t604 h r1 r5 r9 r13 r16 r18 b0 b4 b10 b17
theorem t601 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b10:B 1 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t602 h r1 r5 r9 r13 r16 r18 b0 b4 b10
  · exact t609 h r5 r9 r13 r16 r18 b0 b1 b4 b10
theorem t600 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b11:B 2 3) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x34826 h b1 b3 b11 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x631872 h r6 r10 r13 r15 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x435264 h r6 r10 r13 r15 r17 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t599 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x540682 h b1 b3 b14 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x347392 h r8 r10 r11 r14 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x314880 h r9 r10 r11 r14 r15 r18)
  exact f1x33029 h b0 b2 b8 b15
theorem t598 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x855104 h r6 r10 r11 r16 r18 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x797824 h r7 r10 r11 r13 r18 r19)
  exact f1x198 h b1 b2 b6 b7
theorem t597 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t598 h r5 r9 r10 r11 r13 r16 r18 r19 b0 b1 b2 b3 b4
  · exact t599 h r5 r9 r10 r11 r13 r16 r18 b0 b1 b2 b3 b4 b19
theorem t596 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t597 h r5 r9 r10 r11 r13 r16 r18 b0 b1 b2 b3 b4
  · exact t600 h r5 r9 r10 r13 r16 r18 b0 b1 b2 b3 b4 b11
theorem t595 (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x13864 h r3 r5 r9 r10 r12 r13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x271464 h r3 r5 r6 r10 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x99880 h r3 r5 r9 r10 r15 r16)
  exact f1x36870 h b1 b2 b12 b15
theorem t594 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t595 h r3 r5 r9 r10 r13 r16 r18 b0 b1 b2 b4
  · exact t596 h r5 r9 r10 r13 r16 r18 b0 b1 b2 b3 b4
theorem t593 (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11812 h r2 r5 r9 r10 r11 r13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x74852 h r2 r5 r6 r10 r13 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x296484 h r2 r5 r9 r10 r15 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x328996 h r2 r5 r8 r10 r16 r18)
  exact f1x35136 h b6 b8 b11 b15
theorem t592 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t593 h r2 r5 r9 r10 r13 r16 r18 b0 b1 b4
  · exact t594 h r5 r9 r10 r13 r16 r18 b0 b1 b2 b4
theorem t591 (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x69154 h r1 r5 r9 r10 r11 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x74914 h r1 r5 r7 r10 r13 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x267810 h r1 r5 r9 r10 r12 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x271650 h r1 r5 r8 r10 r13 r18)
  exact f1x6528 h b7 b8 b11 b12
end A5.App.FQuadStar
