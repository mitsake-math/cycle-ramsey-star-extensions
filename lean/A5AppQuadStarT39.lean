import A5AppQuadStarT38
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t722 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x84513 h r0 r5 r9 r11 r14 r16)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x102915 h r0 r1 r9 r12 r15 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x69154 h r1 r5 r9 r10 r11 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x70406 h r1 r2 r8 r9 r12 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x270656 h b6 b8 b13 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197218 h r1 r5 r6 r9 r16 r17)
  exact f1x165120 h b8 b10 b15 b17
theorem t721 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t722 h r0 r5 r9 r11 r12 r16 b4 b13 b18
  · exact t723 h r0 r5 r9 r12 r16 b4 b11 b13 b18
theorem t720 (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t721 h r0 r5 r9 r12 r16 b4 b13 b18
  · exact t724 h r5 r9 r12 r16 b0 b4 b13 b18
theorem t719 (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t720 h r5 r9 r12 r16 b4 b13 b18
  · exact t729 h r5 r9 r16 b4 b12 b13 b18
theorem t718 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x459041 h r0 r5 r8 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x721417 h r0 r3 r9 r16 r17 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t717 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x459785 h r0 r3 r10 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x852997 h r0 r2 r10 r16 r18 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t716 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t717 h r0 r2 r3 r5 r9 r10 r16 r18 b4 b6 b11 b12 b13
  · exact t718 h r0 r2 r3 r5 r9 r16 r18 b4 b6 b10 b11 b12 b13
theorem t715 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x459041 h r0 r5 r8 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x426529 h r0 r5 r9 r15 r17 r18)
  exact f1x35136 h b6 b8 b11 b15
theorem t714 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x267810 h r1 r5 r9 r10 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x852997 h r0 r2 r10 r16 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x296484 h r2 r5 r9 r10 r15 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t713 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x283169 h r0 r5 r9 r12 r14 r18)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t714 h r0 r2 r5 r9 r10 r12 r16 r18 b4 b6 b11 b13 b14
  · exact t715 h r0 r2 r5 r9 r12 r16 r18 b4 b6 b10 b11 b13 b14
theorem t712 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t713 h r0 r2 r5 r9 r12 r16 r18 b4 b6 b11 b13
  · exact t716 h r0 r2 r5 r9 r16 r18 b4 b6 b11 b12 b13
theorem t711 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x268805 h r0 r2 r9 r11 r12 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x147648 h b6 b7 b14 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x852129 h r0 r5 r7 r16 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x328872 h r3 r5 r7 r10 r16 r18)
  exact f1x529472 h b6 b10 b12 b19
end A5.App.FQuadStar
