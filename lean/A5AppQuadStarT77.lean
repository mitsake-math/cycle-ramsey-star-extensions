import A5AppQuadStarT76
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t266 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x266452 h r2 r4 r6 r7 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787604 h r2 r4 r7 r10 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x394516 h r2 r4 r8 r10 r17 r18)
  exact f1x540992 h b6 b8 b14 b19
theorem t265 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t266 h r2 r4 r7 r10 r12 r17 r18 b11 b13 b14 b16
  · exact t267 h r2 r4 r7 r10 r12 r17 b11 b13 b14 b16 b18
theorem t264 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x221184 h b13 b14 b16 b17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t265 h r2 r4 r7 r10 r12 r17 b11 b13 b14 b16
  · exact t268 h r4 r7 r10 r12 r17 b2 b11 b13 b14 b16
theorem t263 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x283665 h r0 r4 r10 r12 r14 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x279826 h r1 r4 r8 r10 r14 r18)
  exact f1x33029 h b0 b2 b8 b15
theorem t262 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x38050 h r1 r5 r7 r10 r12 r15)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x50314 h r1 r3 r7 r10 r14 r15)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x66053 h b0 b2 b9 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573571 h r0 r1 r7 r14 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x168963 h r0 r1 r10 r12 r15 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t261 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t262 h r1 r4 r7 r10 r12 r14 r15 b2 b11 b13 b16
  · exact t263 h r1 r4 r7 r10 r12 r14 b2 b11 b13 b15 b16
theorem t260 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b3:B 0 4) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529542 h r1 r2 r7 r10 r12 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x54277 h r0 r2 r10 r12 r14 r15)
  exact f1x262665 h b0 b3 b9 b18
theorem t259 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r18:R 4 5) (b3:B 0 4) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x266452 h r2 r4 r6 r7 r12 r18)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x283665 h r0 r4 r10 r12 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787604 h r2 r4 r7 r10 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x413716 h r2 r4 r12 r14 r17 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x68160 h b6 b9 b11 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x20900 h r2 r5 r7 r8 r12 r14)
  exact f1x133154 h b1 b5 b11 b17
theorem t258 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x21644 h r2 r3 r7 r10 r12 r14)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t259 h r2 r4 r7 r10 r12 r14 r18 b3 b11 b13 b16
  · exact t260 h r2 r4 r7 r10 r12 r14 b3 b11 b13 b16 b18
theorem t257 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t258 h r2 r4 r7 r10 r12 r14 b11 b13 b16
  · exact t261 h r4 r7 r10 r12 r14 b2 b11 b13 b16
theorem t256 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t257 h r4 r7 r10 r12 r14 b11 b13 b16
  · exact t264 h r4 r7 r10 r12 b11 b13 b14 b16
theorem t255 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t256 h r4 r7 r10 r12 b11 b13 b16
  · exact t269 h r4 r10 r12 b7 b11 b13 b16
end A5.App.FQuadStar
