import A5AppQuadStarT39
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t710 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x459041 h r0 r5 r8 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x426529 h r0 r5 r9 r15 r17 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x721417 h r0 r3 r9 r16 r17 r19)
  exact f1x540992 h b6 b8 b14 b19
theorem t709 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t710 h r0 r5 r9 r11 r16 r17 r18 b1 b4 b6 b13 b14
  · exact t711 h r0 r5 r9 r11 r16 r18 b1 b4 b6 b13 b14 b17
theorem t708 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x69154 h r1 r5 r9 r10 r11 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x854050 h r1 r5 r11 r16 r18 r19)
  exact f1x540992 h b6 b8 b14 b19
theorem t707 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x84513 h r0 r5 r9 r11 r14 r16)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t708 h r0 r1 r5 r9 r11 r16 r18 b4 b6 b13 b14
  · exact t709 h r0 r5 r9 r11 r16 r18 b1 b4 b6 b13 b14
theorem t706 (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t707 h r0 r5 r9 r11 r16 r18 b4 b6 b13
  · exact t712 h r0 r5 r9 r16 r18 b4 b6 b11 b13
theorem t705 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x920128 h r6 r9 r11 r17 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x133480 h r3 r5 r6 r8 r11 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x393896 h r3 r5 r7 r9 r17 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x463936 h r6 r10 r12 r16 r17 r18)
  exact f1x17411 h b0 b1 b10 b14
theorem t704 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264780 h r2 r3 r6 r9 r11 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x70220 h r2 r3 r6 r9 r12 r16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x296484 h r2 r5 r9 r10 r15 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x17411 h b0 b1 b10 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x426529 h r0 r5 r9 r15 r17 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t703 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x264780 h r2 r3 r6 r9 r11 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x855104 h r6 r10 r11 r16 r18 r19)
  exact f1x17411 h b0 b1 b10 b14
theorem t702 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331845 h r0 r2 r6 r12 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623137 h r0 r5 r9 r15 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x918021 h r0 r2 r9 r17 r18 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t701 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x787108 h r2 r5 r7 r9 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x590628 h r2 r5 r8 r9 r16 r19)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t702 h r0 r2 r5 r6 r9 r16 r18 r19 b1 b4 b7 b8 b13 b14
  · exact t703 h r2 r5 r6 r9 r16 r18 r19 b0 b1 b4 b7 b8 b13 b14
theorem t700 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t701 h r2 r5 r6 r9 r16 r18 r19 b1 b4 b13 b14
  · exact t704 h r2 r5 r6 r9 r16 r18 b1 b4 b13 b14 b19
theorem t699 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t700 h r2 r5 r6 r9 r16 r18 b1 b4 b13 b14
  · exact t705 h r5 r6 r9 r16 r18 b1 b2 b4 b13 b14
end A5.App.FQuadStar
