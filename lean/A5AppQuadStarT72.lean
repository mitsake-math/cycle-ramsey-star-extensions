import A5AppQuadStarT71
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t326 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x213073 h r0 r4 r6 r14 r16 r17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t327 h r0 r4 r6 r7 r14 r17 r19 b9 b10 b13 b16
  · exact t330 h r0 r4 r6 r7 r14 r17 b9 b10 b13 b16 b19
theorem t325 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x155793 h r0 r4 r7 r13 r14 r17)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t326 h r0 r4 r6 r7 r14 r17 b9 b10 b13
  · exact t333 h r0 r4 r7 r14 r17 b6 b9 b10 b13
theorem t324 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t325 h r0 r4 r7 r14 r17 b9 b10
  · exact t338 h r4 r7 r14 r17 b0 b9 b10
theorem t323 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x525321 h b0 b3 b10 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x213073 h r0 r4 r6 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x155793 h r0 r4 r7 r13 r14 r17)
  exact f1x73734 h b1 b2 b13 b16
theorem t322 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x213073 h r0 r4 r6 r14 r16 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x725568 h r6 r9 r12 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x475456 h r6 r8 r14 r16 r17 r18)
  exact f1x270346 h b1 b3 b13 b18
theorem t321 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x155793 h r0 r4 r7 r13 r14 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x729408 h r6 r8 r13 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x925888 h r6 r7 r13 r17 r18 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t320 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t321 h r4 r6 r7 r8 r9 r13 r14 r17 r19 b1 b2 b3 b5 b10
  · exact t322 h r4 r6 r7 r8 r9 r14 r17 r19 b1 b2 b3 b5 b10 b13
theorem t319 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t320 h r4 r6 r7 r8 r9 r14 r17 r19 b1 b2 b3 b5 b10
  · exact t323 h r4 r6 r7 r8 r9 r14 r17 b1 b2 b3 b5 b10 b19
theorem t318 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x541272 h r3 r4 r6 r9 r14 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x69848 h r3 r4 r6 r7 r12 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x6808 h r3 r4 r7 r9 r11 r12)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x151689 h r0 r3 r7 r12 r14 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x414336 h r7 r9 r12 r14 r17 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41176 h r3 r4 r6 r7 r13 r15)
  exact f1x557092 h b2 b5 b15 b19
theorem t317 (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x148052 h r2 r4 r6 r9 r14 r17)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t318 h r3 r4 r6 r7 r9 r14 r17 b1 b2 b5 b10
  · exact t319 h r4 r6 r7 r9 r14 r17 b1 b2 b3 b5 b10
theorem t316 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x656024 h r3 r4 r7 r9 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x557744 h r4 r5 r7 r9 r15 r19)
  exact f1x34826 h b1 b3 b11 b15
theorem t315 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x21296 h r4 r5 r8 r9 r12 r14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x414336 h r7 r9 r12 r14 r17 r18)
  exact f1x270656 h b6 b8 b13 b18
end A5.App.FQuadStar
