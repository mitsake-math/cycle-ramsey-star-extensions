import A5AppQuadStarT40
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t698 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x920128 h r6 r9 r11 r17 r18 r19)
  exact f1x525321 h b0 b3 b10 b19
theorem t697 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x855104 h r6 r10 r11 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x463936 h r6 r10 r12 r16 r17 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t696 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x82532 h r2 r5 r6 r9 r14 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x279144 h r3 r5 r6 r9 r14 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x84513 h r0 r5 r9 r11 r14 r16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t697 h r5 r6 r9 r10 r11 r12 r14 r16 r18 b0 b1 b2 b3 b4 b13
  · exact t698 h r5 r6 r9 r11 r12 r14 r16 r18 b0 b1 b2 b3 b4 b10 b13
theorem t695 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t696 h r5 r6 r9 r14 r16 r18 b1 b4 b13
  · exact t699 h r5 r6 r9 r16 r18 b1 b4 b13 b14
theorem t694 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x69154 h r1 r5 r9 r10 r11 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x132101 h b0 b2 b10 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x329801 h r0 r3 r6 r11 r16 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t693 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x328006 h r1 r2 r6 r8 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x82532 h r2 r5 r6 r9 r14 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x655744 h b7 b8 b17 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x266886 h r1 r2 r7 r9 r12 r18)
  exact f1x12312 h b3 b4 b12 b13
theorem t692 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b13:B 2 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197218 h r1 r5 r6 r9 r16 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787042 h r1 r5 r6 r9 r18 r19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t693 h r1 r2 r5 r6 r9 r16 r18 b4 b13 b17 b19
  · exact t694 h r1 r5 r6 r9 r16 r18 b2 b4 b13 b17 b19
theorem t691 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t692 h r1 r5 r6 r9 r16 r18 b4 b13
  · exact t695 h r5 r6 r9 r16 r18 b1 b4 b13
theorem t690 (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t691 h r5 r6 r9 r16 r18 b4 b13
  · exact t706 h r5 r9 r16 r18 b4 b6 b13
theorem t689 (r5:R 0 6) (r9:R 1 5) (r16:R 3 5) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t690 h r5 r9 r16 r18 b4 b13
  · exact t719 h r5 r9 r16 b4 b13 b18
theorem t688 (r5:R 0 6) (r9:R 1 5) (b4:B 0 5) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t689 h r5 r9 r16 b4 b13
  · exact t732 h r5 r9 b4 b13 b16
theorem t687 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (b4:B 0 5) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x65681 h b0 b4 b7 b16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x328064 h b7 b8 b16 b18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11020 h r2 r3 r8 r9 r11 r13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25384 h r3 r5 r8 r9 r13 r14)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x533282 h r1 r5 r8 r9 r13 r19)
  exact f1x575488 h b11 b14 b15 b19
end A5.App.FQuadStar
