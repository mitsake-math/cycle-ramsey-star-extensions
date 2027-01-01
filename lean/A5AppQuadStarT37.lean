import A5AppQuadStarT36
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t746 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (b4:B 0 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t747 h r0 r3 r5 r7 r9 r11 r14 r15 b4 b6 b12 b13 b16
  · exact t748 h r0 r3 r5 r7 r9 r11 r15 b4 b6 b12 b13 b14 b16
theorem t745 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x137505 h r0 r5 r8 r11 r12 r17)
  exact f1x221184 h b13 b14 b16 b17
theorem t744 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x151689 h r0 r3 r7 r12 r14 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x18856 h r3 r5 r7 r8 r11 r14)
  exact f1x165120 h b8 b10 b15 b17
theorem t743 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x530593 h r0 r5 r7 r11 r12 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x7336 h r3 r5 r7 r10 r11 r12)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t744 h r0 r3 r5 r7 r9 r11 r12 r14 b4 b6 b10 b13 b16 b19
  · exact t745 h r0 r3 r5 r7 r9 r11 r12 b4 b6 b10 b13 b14 b16 b19
theorem t742 (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8273 h b0 b4 b6 b13)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t743 h r0 r3 r5 r7 r9 r11 r12 b4 b6 b13 b16
  · exact t746 h r0 r3 r5 r7 r9 r11 b4 b6 b12 b13 b16
theorem t741 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r19:R 4 6) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x557282 h r1 r5 r6 r7 r15 r19)
  exact f1x65681 h b0 b4 b7 b16
theorem t740 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r19:R 4 6) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x540876 h r2 r3 r6 r7 r14 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x526692 h r2 r5 r6 r8 r11 r19)
  exact f1x328064 h b7 b8 b16 b18
theorem t739 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x221184 h b13 b14 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x279144 h r3 r5 r6 r9 r14 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x983040 h b16 b17 b18 b19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t740 h r2 r3 r5 r6 r9 r11 r14 r19 b4 b13 b16 b17 b18
  · exact t741 h r3 r5 r6 r9 r11 r14 r19 b2 b4 b13 b16 b17 b18
theorem t738 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (b4:B 0 5) (b8:B 1 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262417 h b0 b4 b8 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x328064 h b7 b8 b16 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x135400 h r3 r5 r6 r7 r12 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x180297 h r0 r3 r6 r14 r15 r17)
  exact f1x811008 h b13 b14 b18 b19
theorem t737 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b8:B 1 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x264780 h r2 r3 r6 r9 r11 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x279144 h r3 r5 r6 r9 r14 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x393896 h r3 r5 r7 r9 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x920128 h r6 r9 r11 r17 r18 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x65681 h b0 b4 b7 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x426529 h r0 r5 r9 r15 r17 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x558208 h b7 b10 b15 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x138249 h r0 r3 r10 r11 r12 r17)
  exact f1x110592 h b12 b13 b15 b16
theorem t736 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x133480 h r3 r5 r6 r8 r11 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t737 h r3 r5 r6 r9 r11 r17 r18 b4 b8 b13 b16
  · exact t738 h r3 r5 r6 r9 r11 r17 b4 b8 b13 b16 b18
theorem t735 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t736 h r3 r5 r6 r9 r11 r17 b4 b13 b16
  · exact t739 h r3 r5 r6 r9 r11 b4 b13 b16 b17
end A5.App.FQuadStar
