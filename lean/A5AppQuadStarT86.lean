import A5AppQuadStarT85
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t158 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t159 h r1 r4 r5 r10 r11 r12 r14 r16 r18 b0 b7 b8 b9 b13
  · exact t160 h r1 r4 r10 r11 r12 r14 r16 r18 b0 b5 b7 b8 b9 b13
theorem t157 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x13056 h b8 b9 b12 b13)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t158 h r1 r4 r10 r11 r12 r14 r16 r18 b0 b7 b8 b9 b13
  · exact t161 h r1 r4 r10 r11 r12 r14 r16 b0 b7 b8 b9 b13 b18
theorem t156 (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x279826 h r1 r4 r8 r10 r14 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x67928 h r3 r4 r6 r8 r11 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134410 h r1 r3 r8 r10 r11 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x19724 h r2 r3 r8 r10 r11 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x608280 h r3 r4 r11 r14 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x36130 h r1 r5 r8 r10 r11 r15)
  exact f1x295552 h b7 b9 b15 b18
theorem t155 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x83090 h r1 r4 r7 r10 r14 r16)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t156 h r1 r4 r8 r10 r11 r14 r16 b0 b7 b9 b13
  · exact t157 h r1 r4 r10 r11 r14 r16 b0 b7 b8 b9 b13
theorem t154 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270346 h b1 b3 b13 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x347392 h r8 r10 r11 r14 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x314880 h r9 r10 r11 r14 r15 r18)
  exact f1x33029 h b0 b2 b8 b15
theorem t153 (r3:R 0 4) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b13:B 2 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x22040 h r3 r4 r9 r10 r12 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x608280 h r3 r4 r11 r14 r16 r19)
  exact f1x528418 h b1 b5 b12 b19
theorem t152 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b13:B 2 5) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t153 h r3 r4 r9 r10 r11 r14 r16 b0 b1 b2 b5 b13
  · exact t154 h r4 r9 r10 r11 r14 r16 b0 b1 b2 b3 b5 b13
theorem t151 (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b13:B 2 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x19120 h r4 r5 r7 r9 r11 r14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x68720 h r4 r5 r6 r10 r11 r16)
  exact f1x198 h b1 b2 b6 b7
theorem t150 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b13:B 2 5) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t151 h r4 r5 r9 r10 r11 r14 r16 b0 b1 b2 b13
  · exact t152 h r4 r9 r10 r11 r14 r16 b0 b1 b2 b5 b13
theorem t149 (r1:R 0 2) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b13:B 2 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x69154 h r1 r5 r9 r10 r11 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134674 h r1 r4 r9 r10 r11 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x83090 h r1 r4 r7 r10 r14 r16)
  exact f1x131233 h b0 b5 b7 b17
theorem t148 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b13:B 2 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x19988 h r2 r4 r9 r10 r11 r14)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t149 h r1 r4 r9 r10 r11 r14 r16 b0 b2 b13
  · exact t150 h r4 r9 r10 r11 r14 r16 b0 b1 b2 b13
theorem t147 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b13:B 2 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x85009 h r0 r4 r10 r11 r14 r16)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t148 h r4 r9 r10 r11 r14 r16 b0 b13
  · exact t155 h r4 r10 r11 r14 r16 b0 b9 b13
end A5.App.FQuadStar
