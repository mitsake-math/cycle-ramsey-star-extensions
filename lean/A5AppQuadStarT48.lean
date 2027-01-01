import A5AppQuadStarT47
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t614 (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b10:B 1 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x920128 h r6 r9 r11 r17 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x725568 h r6 r9 r12 r16 r17 r19)
  exact f1x6156 h b2 b3 b11 b12
theorem t613 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b10:B 1 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t614 h r5 r6 r9 r13 r14 r16 r17 r18 r19 b0 b1 b2 b3 b4 b10
  · exact t615 h r5 r9 r13 r14 r16 r17 r18 r19 b0 b1 b2 b3 b4 b6 b10
theorem t612 (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b10:B 1 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25384 h r3 r5 r8 r9 r13 r14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x279144 h r3 r5 r6 r9 r14 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x393896 h r3 r5 r7 r9 r17 r18)
  exact f1x198 h b1 b2 b6 b7
theorem t611 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b10:B 1 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t612 h r3 r5 r9 r13 r14 r16 r17 r18 b0 b1 b2 b4 b10
  · exact t613 h r5 r9 r13 r14 r16 r17 r18 b0 b1 b2 b3 b4 b10
theorem t610 (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b10:B 1 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x25252 h r2 r5 r7 r9 r13 r14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x82532 h r2 r5 r6 r9 r14 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x319524 h r2 r5 r13 r14 r15 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x348196 h r2 r5 r12 r14 r16 r18)
  exact f1x37056 h b6 b7 b12 b15
theorem t609 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t610 h r2 r5 r9 r13 r14 r16 r18 b0 b1 b4 b10
  · exact t611 h r5 r9 r13 r14 r16 r18 b0 b1 b2 b4 b10
theorem t608 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x264842 h r1 r3 r7 r9 r11 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x68362 h r1 r3 r8 r9 r11 r16)
  exact f1x655744 h b7 b8 b17 b19
theorem t607 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x328006 h r1 r2 r6 r8 r16 r18)
  exact f1x655744 h b7 b8 b17 b19
theorem t606 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t607 h r1 r2 r3 r5 r6 r9 r13 r16 r18 b0 b4 b10 b17 b19
  · exact t608 h r1 r2 r3 r5 r9 r13 r16 r18 b0 b4 b6 b10 b17 b19
theorem t605 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b4:B 0 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x787042 h r1 r5 r6 r9 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x533282 h r1 r5 r8 r9 r13 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x787108 h r2 r5 r7 r9 r18 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x854050 h r1 r5 r11 r16 r18 r19)
  exact f1x134208 h b6 b10 b11 b17
theorem t604 (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t605 h r1 r2 r5 r9 r13 r16 r18 r19 b0 b4 b10 b17
  · exact t606 h r1 r2 r5 r9 r13 r16 r18 b0 b4 b10 b17 b19
theorem t603 (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b10:B 1 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x197218 h r1 r5 r6 r9 r16 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x139938 h r1 r5 r7 r9 r13 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x462882 h r1 r5 r12 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x434210 h r1 r5 r13 r15 r17 r18)
  exact f1x37056 h b6 b7 b12 b15
end A5.App.FQuadStar
