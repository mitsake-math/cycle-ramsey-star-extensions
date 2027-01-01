import A5AppQuadStarT81
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t206 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x38050 h r1 r5 r7 r10 r12 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529542 h r1 r2 r7 r10 r12 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t205 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x558150 h r1 r2 r6 r10 r15 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x37988 h r2 r5 r6 r10 r12 r15)
  exact f1x524577 h b0 b5 b8 b19
theorem t204 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x13056 h b8 b9 b12 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x99072 h b8 b9 b15 b16)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t205 h r1 r2 r4 r6 r10 r11 r12 r15 r18 b0 b8 b9 b13 b16
  · exact t206 h r1 r2 r4 r10 r11 r12 r15 r18 b0 b6 b8 b9 b13 b16
theorem t203 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x264594 h r1 r4 r7 r8 r11 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x264532 h r2 r4 r6 r8 r11 r18)
  exact f1x73920 h b6 b7 b13 b16
theorem t202 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t203 h r1 r2 r4 r8 r10 r11 r18 b0 b9 b13 b16
  · exact t204 h r1 r2 r4 r10 r11 r18 b0 b8 b9 b13 b16
theorem t201 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x13056 h b8 b9 b12 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x297041 h r0 r4 r6 r11 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x427025 h r0 r4 r10 r15 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x264594 h r1 r4 r7 r8 r11 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x296112 h r4 r5 r7 r10 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787604 h r2 r4 r7 r10 r18 r19)
  exact f1x528418 h b1 b5 b12 b19
theorem t200 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x268433 h r0 r4 r7 r11 r12 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x283665 h r0 r4 r10 r12 r14 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x73920 h b6 b7 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x297041 h r0 r4 r6 r11 r15 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x267376 h r4 r5 r6 r10 r12 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x264532 h r2 r4 r6 r8 r11 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787538 h r1 r4 r6 r10 r18 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t199 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t200 h r0 r4 r10 r11 r12 r18 b9 b13 b16
  · exact t201 h r0 r4 r10 r11 r18 b9 b12 b13 b16
theorem t198 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t199 h r0 r4 r10 r11 r18 b9 b13 b16
  · exact t202 h r4 r10 r11 r18 b0 b9 b13 b16
theorem t197 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x221184 h b13 b14 b16 b17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x134674 h r1 r4 r9 r10 r11 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x400896 h r9 r10 r11 r12 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x394516 h r2 r4 r8 r10 r17 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x394764 h r2 r3 r9 r10 r17 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4355 h b0 b1 b8 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x918021 h r0 r2 r9 r17 r18 r19)
  exact f1x540682 h b1 b3 b14 b19
theorem t196 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x19988 h r2 r4 r9 r10 r11 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x314880 h r9 r10 r11 r14 r15 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134674 h r1 r4 r9 r10 r11 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x279826 h r1 r4 r8 r10 r14 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x280074 h r1 r3 r9 r10 r14 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x33029 h b0 b2 b8 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x803331 h r0 r1 r9 r14 r18 r19)
  exact f1x655372 h b2 b3 b17 b19
theorem t195 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t196 h r4 r9 r10 r11 r14 r18 b13 b16
  · exact t197 h r4 r9 r10 r11 r18 b13 b14 b16
end A5.App.FQuadStar
