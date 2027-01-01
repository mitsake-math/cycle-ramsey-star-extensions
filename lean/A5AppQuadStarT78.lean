import A5AppQuadStarT77
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t254 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x427025 h r0 r4 r10 r15 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x197912 h r3 r4 r8 r10 r16 r17)
  exact f1x524577 h b0 b5 b8 b19
theorem t253 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x267376 h r4 r5 r6 r10 r12 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x99880 h r3 r5 r9 r10 r15 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x328872 h r3 r5 r7 r10 r16 r18)
  exact f1x10880 h b7 b9 b11 b13
theorem t252 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x811008 h b13 b14 b18 b19)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t253 h r3 r4 r5 r10 r12 r15 r16 r18 b1 b11 b13 b14 b19
  · exact t254 h r3 r4 r10 r12 r15 r16 r18 b1 b5 b11 b13 b14 b19
theorem t251 (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x787604 h r2 r4 r7 r10 r18 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x591000 h r3 r4 r7 r10 r16 r19)
  exact f1x270346 h b1 b3 b13 b18
theorem t250 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x659525 h r0 r2 r6 r12 r17 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x721169 h r0 r4 r8 r16 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623633 h r0 r4 r10 r15 r16 r19)
  exact f1x35136 h b6 b8 b11 b15
theorem t249 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t250 h r0 r2 r4 r10 r12 r16 r17 r19 b1 b5 b11 b13 b14
  · exact t251 h r2 r4 r10 r12 r16 r17 r19 b0 b1 b5 b11 b13 b14
theorem t248 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x2179 h b0 b1 b7 b11)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623633 h r0 r4 r10 r15 r16 r19)
  exact f1x305152 h b11 b13 b15 b18
theorem t247 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x2179 h b0 b1 b7 b11)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623633 h r0 r4 r10 r15 r16 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x852997 h r0 r2 r10 r16 r18 r19)
  exact f1x198 h b1 b2 b6 b7
theorem t246 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x852129 h r0 r5 r7 r16 r18 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x787604 h r2 r4 r7 r10 r18 r19)
  exact f1x2117 h b0 b2 b6 b11
theorem t245 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x267376 h r4 r5 r6 r10 r12 r18)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t246 h r4 r5 r7 r10 r12 r16 r18 r19 b1 b6 b11 b13 b14
  · exact t247 h r4 r5 r10 r12 r16 r18 r19 b1 b6 b7 b11 b13 b14
theorem t244 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t245 h r4 r5 r10 r12 r16 r18 r19 b1 b11 b13 b14
  · exact t248 h r4 r5 r10 r12 r16 r19 b1 b11 b13 b14 b18
theorem t243 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t244 h r4 r5 r10 r12 r16 r19 b1 b11 b13 b14
  · exact t249 h r4 r10 r12 r16 r19 b1 b5 b11 b13 b14
end A5.App.FQuadStar
