import A5AppQuadStarT73
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t302 (r4:R 0 5) (r10:R 1 6) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t303 h r1 r4 r10 r14 r16 r18 r19 b11 b12 b13 b15 b17
  · exact t304 h r4 r10 r14 r16 r18 r19 b1 b11 b12 b13 b15 b17
theorem t301 (r4:R 0 5) (r10:R 1 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x197714 h r1 r4 r6 r10 r16 r17)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4355 h b0 b1 b8 b12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x213073 h r0 r4 r6 r14 r16 r17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x459785 h r0 r3 r10 r16 r17 r18)
  exact f1x34826 h b1 b3 b11 b15
theorem t300 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x394516 h r2 r4 r8 r10 r17 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x197912 h r3 r4 r8 r10 r16 r17)
  exact f1x6156 h b2 b3 b11 b12
theorem t299 (r4:R 0 5) (r10:R 1 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t300 h r4 r8 r10 r16 r17 r18 b11 b12 b13 b15
  · exact t301 h r4 r10 r16 r17 r18 b8 b11 b12 b13 b15
theorem t298 (r4:R 0 5) (r10:R 1 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x110592 h b12 b13 b15 b16)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t299 h r4 r10 r16 r17 r18 b11 b12 b13 b15
  · exact t302 h r4 r10 r16 r18 b11 b12 b13 b15 b17
theorem t297 (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x296484 h r2 r5 r9 r10 r15 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x296112 h r4 r5 r7 r10 r15 r18)
  exact f1x10880 h b7 b9 b11 b13
theorem t296 (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x427025 h r0 r4 r10 r15 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x394516 h r2 r4 r8 r10 r17 r18)
  exact f1x4355 h b0 b1 b8 b12
theorem t295 (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t296 h r2 r4 r10 r15 r17 r18 b1 b11 b12 b13 b16
  · exact t297 h r2 r4 r10 r15 r18 b1 b11 b12 b13 b16 b17
theorem t294 (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x528418 h b1 b5 b12 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x99632 h r4 r5 r8 r10 r15 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4355 h b0 b1 b8 b12)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x296112 h r4 r5 r7 r10 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x99880 h r3 r5 r9 r10 r15 r16)
  exact f1x13056 h b8 b9 b12 b13
theorem t293 (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x623633 h r0 r4 r10 r15 r16 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x590256 h r4 r5 r7 r8 r16 r19)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x558612 h r2 r4 r9 r10 r15 r19)
  exact f1x6156 h b2 b3 b11 b12
theorem t292 (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t293 h r4 r10 r15 r16 r19 b1 b11 b12 b13
  · exact t294 h r4 r10 r15 r16 b1 b11 b12 b13 b19
theorem t291 (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t292 h r4 r10 r15 r16 b1 b11 b12 b13
  · exact t295 h r4 r10 r15 b1 b11 b12 b13 b16
end A5.App.FQuadStar
