import A5AppQuadStarT75
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t278 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t279 h r1 r4 r6 r10 r15 b11 b12 b13
  · exact t282 h r1 r4 r10 r15 b6 b11 b12 b13
theorem t277 (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t278 h r1 r4 r10 r15 b11 b12 b13
  · exact t291 h r4 r10 r15 b1 b11 b12 b13
theorem t276 (r4:R 0 5) (r10:R 1 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t277 h r4 r10 r15 b11 b12 b13
  · exact t298 h r4 r10 b11 b12 b13 b15
theorem t275 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x327692 h b2 b3 b16 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x22040 h r3 r4 r9 r10 r12 r14)
  exact f1x811008 h b13 b14 b18 b19
theorem t274 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r18:R 4 5) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x267810 h r1 r5 r9 r10 r12 r18)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x18468 h b2 b5 b11 b14)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x283665 h r0 r4 r10 r12 r14 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x279826 h r1 r4 r8 r10 r14 r18)
  exact f1x524577 h b0 b5 b8 b19
theorem t273 (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529938 h r1 r4 r9 r10 r12 r19)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t274 h r1 r4 r6 r9 r10 r12 r18 b2 b7 b11 b13 b16 b19
  · exact t275 h r1 r4 r6 r9 r10 r12 b2 b7 b11 b13 b16 b18 b19
theorem t272 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r18:R 4 5) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x283665 h r0 r4 r10 r12 r14 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t271 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x136268 h r2 r3 r6 r10 r12 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x148052 h r2 r4 r6 r9 r14 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x394516 h r2 r4 r8 r10 r17 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x32905 h b0 b3 b7 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x659525 h r0 r2 r6 r12 r17 r19)
  exact f1x575488 h b11 b14 b15 b19
theorem t270 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x37460 h r2 r4 r6 r9 r12 r15)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x267376 h r4 r5 r6 r10 r12 r18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t271 h r2 r4 r6 r9 r10 r12 r17 r18 b5 b7 b11 b13 b15 b16
  · exact t272 h r2 r4 r6 r9 r10 r12 r18 b5 b7 b11 b13 b15 b16 b17
theorem t269 (r4:R 0 5) (r10:R 1 6) (r12:R 2 4) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x73920 h b6 b7 b13 b16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t270 h r2 r4 r6 r9 r10 r12 b7 b11 b13 b16
  · exact t273 h r4 r6 r9 r10 r12 b2 b7 b11 b13 b16
theorem t268 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x135586 h r1 r5 r7 r8 r12 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x38050 h r1 r5 r7 r10 r12 r15)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x33029 h b0 b2 b8 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x659587 h r0 r1 r7 r12 r17 r19)
  exact f1x575488 h b11 b14 b15 b19
theorem t267 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x811008 h b13 b14 b18 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x529542 h r1 r2 r7 r10 r12 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x558612 h r2 r4 r9 r10 r15 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8707 h b0 b1 b9 b13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x659525 h r0 r2 r6 r12 r17 r19)
  exact f1x68160 h b6 b9 b11 b16
end A5.App.FQuadStar
