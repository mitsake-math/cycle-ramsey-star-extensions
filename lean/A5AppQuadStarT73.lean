import A5AppQuadStarT72
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t314 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t315 h r4 r5 r7 r9 r12 r14 r17 b1 b6 b10 b11 b13
  · exact t316 h r4 r5 r7 r9 r14 r17 b1 b6 b10 b11 b12 b13
theorem t313 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x155793 h r0 r4 r7 r13 r14 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x25252 h r2 r5 r7 r9 r13 r14)
  exact f1x2117 h b0 b2 b6 b11
theorem t312 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t313 h r4 r5 r7 r9 r13 r14 r17 b1 b6 b10 b11
  · exact t314 h r4 r5 r7 r9 r14 r17 b1 b6 b10 b11 b13
theorem t311 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x148052 h r2 r4 r6 r9 r14 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x139504 h r4 r5 r6 r7 r13 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x82160 h r4 r5 r6 r7 r14 r16)
  exact f1x73734 h b1 b2 b13 b16
theorem t310 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b10:B 1 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x19120 h r4 r5 r7 r9 r11 r14)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t311 h r4 r5 r6 r7 r9 r14 r17 b1 b10 b11
  · exact t312 h r4 r5 r7 r9 r14 r17 b1 b6 b10 b11
theorem t309 (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b10:B 1 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x148114 h r1 r4 r7 r9 r14 r17)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t310 h r4 r5 r7 r9 r14 r17 b1 b10
  · exact t317 h r4 r7 r9 r14 r17 b1 b5 b10
theorem t308 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b10:B 1 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t309 h r4 r7 r9 r14 r17 b10
  · exact t324 h r4 r7 r14 r17 b9 b10
theorem t307 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t308 h r4 r7 r14 r17 b10
  · exact t355 h r4 r7 r14 b10 b17
theorem t306 (r4:R 0 5) (r14:R 2 6) (b10:B 1 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t307 h r4 r7 r14 b10
  · exact t390 h r4 r14 b7 b10
theorem t305 (r4:R 0 5) (b10:B 1 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t306 h r4 r14 b10
  · exact t467 h r4 b10 b14
theorem t304 (r4:R 0 5) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x2179 h b0 b1 b7 b11)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x802897 h r0 r4 r6 r14 r18 r19)
  exact f1x37056 h b6 b7 b12 b15
theorem t303 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x83090 h r1 r4 r7 r10 r14 r16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x787538 h r1 r4 r6 r10 r18 r19)
  exact f1x37056 h b6 b7 b12 b15
end A5.App.FQuadStar
