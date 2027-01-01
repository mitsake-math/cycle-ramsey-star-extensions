import A5AppQuadStarT37
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t734 (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t735 h r3 r5 r6 r9 r11 b4 b13 b16
  · exact t742 h r3 r5 r9 r11 b4 b6 b13 b16
theorem t733 (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t734 h r3 r5 r9 r11 b4 b13 b16
  · exact t749 h r5 r9 r11 b3 b4 b13 b16
theorem t732 (r5:R 0 6) (r9:R 1 5) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t733 h r5 r9 r11 b4 b13 b16
  · exact t758 h r5 r9 b4 b11 b13 b16
theorem t731 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (b4:B 0 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8273 h b0 b4 b6 b13)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x270656 h b6 b8 b13 b18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x68362 h r1 r3 r8 r9 r11 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197416 h r3 r5 r8 r9 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x590628 h r2 r5 r8 r9 r16 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t730 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (b4:B 0 5) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x98890 h r1 r3 r6 r9 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197218 h r1 r5 r6 r9 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x82532 h r2 r5 r6 r9 r14 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t729 (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (b4:B 0 5) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t730 h r1 r3 r5 r6 r9 r16 b4 b12 b13 b18
  · exact t731 h r1 r3 r5 r9 r16 b4 b6 b12 b13 b18
theorem t728 (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133480 h r3 r5 r6 r8 r11 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x35944 h r3 r5 r6 r10 r11 r15)
  exact f1x132101 h b0 b2 b10 b17
theorem t727 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x98890 h r1 r3 r6 r9 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164194 h r1 r5 r6 r8 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x36130 h r1 r5 r8 r10 r11 r15)
  exact f1x132101 h b0 b2 b10 b17
theorem t726 (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t727 h r1 r5 r6 r8 r9 r11 r12 r15 r16 b0 b2 b4 b13 b18
  · exact t728 h r5 r6 r8 r9 r11 r12 r15 r16 b0 b1 b2 b4 b13 b18
theorem t725 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x70406 h r1 r2 r8 r9 r12 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x70220 h r2 r3 r6 r9 r12 r16)
  exact f1x270346 h b1 b3 b13 b18
theorem t724 (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t725 h r2 r5 r6 r8 r9 r12 r16 b0 b4 b13 b18
  · exact t726 h r5 r6 r8 r9 r12 r16 b0 b2 b4 b13 b18
theorem t723 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r16:R 3 5) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x102915 h r0 r1 r9 r12 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x623137 h r0 r5 r9 r15 r16 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x70220 h r2 r3 r6 r9 r12 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x99880 h r3 r5 r9 r10 r15 r16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x197416 h r3 r5 r8 r9 r16 r17)
  exact f1x270656 h b6 b8 b13 b18
end A5.App.FQuadStar
