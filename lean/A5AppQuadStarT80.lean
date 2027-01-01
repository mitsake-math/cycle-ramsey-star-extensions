import A5AppQuadStarT79
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t230 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t231 h r4 r10 r12 r14 r16 b11 b13
  · exact t236 h r4 r10 r12 r16 b11 b13 b14
theorem t229 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t230 h r4 r10 r12 r16 b11 b13
  · exact t255 h r4 r10 r12 b11 b13 b16
theorem t228 (r4:R 0 5) (r10:R 1 6) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t229 h r4 r10 r12 b11 b13
  · exact t276 h r4 r10 b11 b12 b13
theorem t227 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x13056 h b8 b9 b12 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134674 h r1 r4 r9 r10 r11 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x19988 h r2 r4 r9 r10 r11 r14)
  exact f1x221184 h b13 b14 b16 b17
theorem t226 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529542 h r1 r2 r7 r10 r12 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x811008 h b13 b14 b18 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x19988 h r2 r4 r9 r10 r11 r14)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262665 h b0 b3 b9 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x54277 h r0 r2 r10 r12 r14 r15)
  exact f1x99072 h b8 b9 b15 b16
theorem t225 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x270656 h b6 b8 b13 b18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x328064 h b7 b8 b16 b18)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t226 h r1 r2 r4 r6 r7 r10 r11 r12 b3 b8 b13 b16 b18
  · exact t227 h r1 r2 r4 r6 r7 r10 r11 b3 b8 b12 b13 b16 b18
theorem t224 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x35602 h r1 r4 r8 r9 r11 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x36130 h r1 r5 r8 r10 r11 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x50438 h r1 r2 r8 r10 r14 r15)
  exact f1x20520 h b3 b5 b12 b14
theorem t223 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b3:B 0 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x6932 h r2 r4 r8 r9 r11 r12)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x136454 h r1 r2 r8 r10 r12 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x7460 h r2 r5 r8 r10 r11 r12)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262665 h b0 b3 b9 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x531461 h r0 r2 r10 r11 r12 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t222 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t223 h r1 r2 r4 r8 r10 r11 r12 b3 b13 b16 b18
  · exact t224 h r1 r2 r4 r8 r10 r11 b3 b12 b13 b16 b18
theorem t221 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t222 h r1 r2 r4 r8 r10 r11 b3 b13 b16 b18
  · exact t225 h r1 r2 r4 r10 r11 b3 b8 b13 b16 b18
theorem t220 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x165400 h r3 r4 r9 r10 r15 r17)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x270656 h b6 b8 b13 b18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x35602 h r1 r4 r8 r9 r11 r15)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x19724 h r2 r3 r8 r10 r11 r14)
  exact f1x221184 h b13 b14 b16 b17
theorem t219 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b1:B 0 2) (b5:B 0 6) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8707 h b0 b1 b9 b13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x52233 h r0 r3 r10 r11 r14 r15)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x527436 h r2 r3 r6 r10 r11 r19)
  exact f1x528418 h b1 b5 b12 b19
end A5.App.FQuadStar
