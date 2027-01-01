import A5AppQuadStarT28
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t842 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x36130 h r1 r5 r8 r10 r11 r15)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x137505 h r0 r5 r8 r11 r12 r17)
  exact f1x266816 h b6 b9 b12 b18
theorem t841 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x787968 h b9 b10 b18 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x36130 h r1 r5 r8 r10 r11 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x7460 h r2 r5 r8 r10 r11 r12)
  exact f1x266258 h b1 b4 b12 b18
theorem t840 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272645 h r0 r2 r8 r11 r13 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x295552 h b7 b9 b15 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x51489 h r0 r5 r8 r11 r14 r15)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t841 h r0 r2 r5 r6 r8 r11 r13 r15 b4 b7 b9 b14 b16 b18
  · exact t842 h r0 r2 r5 r8 r11 r13 r15 b4 b6 b7 b9 b14 b16 b18
theorem t839 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t840 h r0 r2 r5 r8 r11 r13 b4 b7 b9 b16
  · exact t843 h r0 r2 r5 r8 r13 b4 b7 b9 b11 b16
theorem t838 (r5:R 0 6) (r13:R 2 5) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x65681 h b0 b4 b7 b16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t839 h r0 r2 r5 r8 r13 b4 b7 b9 b16
  · exact t846 h r0 r2 r5 r13 b4 b7 b8 b9 b16
theorem t837 (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x526692 h r2 r5 r6 r8 r11 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x49508 h r2 r5 r6 r8 r14 r15)
  exact f1x540682 h b1 b3 b14 b19
theorem t836 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x51489 h r0 r5 r8 r11 r14 r15)
  exact f1x540682 h b1 b3 b14 b19
theorem t835 (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t836 h r0 r5 r6 r7 r8 r11 r13 r15 b1 b3 b4 b9 b16
  · exact t837 h r5 r6 r7 r8 r11 r13 r15 b0 b1 b3 b4 b9 b16
theorem t834 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270726 h r1 r2 r7 r8 r13 r18)
  exact f1x262665 h b0 b3 b9 b18
theorem t833 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b12:B 2 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x266816 h b6 b9 b12 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x557282 h r1 r5 r6 r7 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164194 h r1 r5 r6 r8 r15 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t832 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x135586 h r1 r5 r7 r8 r12 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x38050 h r1 r5 r7 r10 r12 r15)
  exact f1x198144 h b9 b10 b16 b17
theorem t831 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t832 h r0 r1 r2 r5 r7 r8 r12 r13 r15 b3 b4 b9 b16 b18
  · exact t833 h r0 r1 r2 r5 r7 r8 r13 r15 b3 b4 b9 b12 b16 b18
end A5.App.FQuadStar
