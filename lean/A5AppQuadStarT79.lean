import A5AppQuadStarT78
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t242 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t243 h r4 r10 r12 r16 r19 b1 b11 b13 b14
  · exact t252 h r4 r10 r12 r16 b1 b11 b13 b14 b19
theorem t241 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x70034 h r1 r4 r7 r8 r12 r16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x99632 h r4 r5 r8 r10 r15 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x16481 h b0 b5 b6 b14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x102915 h r0 r1 r9 r12 r15 r16)
  exact f1x10880 h b7 b9 b11 b13
theorem t240 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x102481 h r0 r4 r6 r12 r15 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x98642 h r1 r4 r6 r8 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197714 h r1 r4 r6 r10 r16 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t239 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x811008 h b13 b14 b18 b19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t240 h r1 r4 r6 r10 r12 r15 r16 r18 b11 b13 b14 b19
  · exact t241 h r1 r4 r10 r12 r15 r16 r18 b6 b11 b13 b14 b19
theorem t238 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x529938 h r1 r4 r9 r10 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x725010 h r1 r4 r12 r16 r17 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x70034 h r1 r4 r7 r8 r12 r16)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x529542 h r1 r2 r7 r10 r12 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x38050 h r1 r5 r7 r10 r12 r15)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x33029 h b0 b2 b8 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331907 h r0 r1 r7 r12 r16 r18)
  exact f1x305152 h b11 b13 b15 b18
theorem t237 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t238 h r1 r4 r10 r12 r16 r19 b11 b13 b14
  · exact t239 h r1 r4 r10 r12 r16 b11 b13 b14 b19
theorem t236 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t237 h r1 r4 r10 r12 r16 b11 b13 b14
  · exact t242 h r4 r10 r12 r16 b1 b11 b13 b14
theorem t235 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x22040 h r3 r4 r9 r10 r12 r14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x217112 h r3 r4 r12 r14 r16 r17)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8707 h b0 b1 b9 b13)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x118832 h r4 r5 r12 r14 r15 r16)
  exact f1x305152 h b11 b13 b15 b18
theorem t234 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x283665 h r0 r4 r10 r12 r14 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x349312 h r7 r10 r12 r14 r16 r18)
  exact f1x2179 h b0 b1 b7 b11
theorem t233 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t234 h r4 r10 r12 r14 r16 r18 b1 b11 b13
  · exact t235 h r4 r10 r12 r14 r16 b1 b11 b13 b18
theorem t232 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x83090 h r1 r4 r7 r10 r14 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x10880 h b7 b9 b11 b13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x83462 h r1 r2 r9 r10 r14 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529938 h r1 r4 r9 r10 r12 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x22040 h r3 r4 r9 r10 r12 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x120320 h r9 r10 r12 r14 r15 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x32905 h b0 b3 b7 b15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x213507 h r0 r1 r9 r14 r16 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t231 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t232 h r1 r4 r10 r12 r14 r16 b11 b13
  · exact t233 h r4 r10 r12 r14 r16 b1 b11 b13
end A5.App.FQuadStar
