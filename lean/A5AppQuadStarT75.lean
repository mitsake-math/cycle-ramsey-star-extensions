import A5AppQuadStarT74
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t290 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x16481 h b0 b5 b6 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x427025 h r0 r4 r10 r15 r17 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t289 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x50314 h r1 r3 r7 r10 r14 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x148114 h r1 r4 r7 r9 r14 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x279826 h r1 r4 r8 r10 r14 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4169 h b0 b3 b6 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573571 h r0 r1 r7 r14 r15 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t288 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x68160 h b6 b9 b11 b16)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x296112 h r4 r5 r7 r10 r15 r18)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t289 h r1 r4 r7 r9 r10 r14 r15 r18 b5 b6 b11 b12 b13 b16
  · exact t290 h r1 r4 r7 r9 r10 r15 r18 b5 b6 b11 b12 b13 b14 b16
theorem t287 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x83090 h r1 r4 r7 r10 r14 r16)
  exact f1x540992 h b6 b8 b14 b19
theorem t286 (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x197912 h r3 r4 r8 r10 r16 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x99632 h r4 r5 r8 r10 r15 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4169 h b0 b3 b6 b12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x180483 h r0 r1 r8 r14 r15 r17)
  exact f1x20520 h b3 b5 b12 b14
theorem t285 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t286 h r1 r4 r8 r10 r15 r16 r17 b6 b11 b12 b13 b19
  · exact t287 h r1 r4 r10 r15 r16 r17 b6 b8 b11 b12 b13 b19
theorem t284 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x623633 h r0 r4 r10 r15 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x638994 h r1 r4 r14 r15 r16 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x558612 h r2 r4 r9 r10 r15 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x591000 h r3 r4 r7 r10 r16 r19)
  exact f1x10880 h b7 b9 b11 b13
theorem t283 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t284 h r1 r4 r10 r15 r16 r19 b6 b11 b12 b13
  · exact t285 h r1 r4 r10 r15 r16 b6 b11 b12 b13 b19
theorem t282 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t283 h r1 r4 r10 r15 r16 b6 b11 b12 b13
  · exact t288 h r1 r4 r10 r15 b6 b11 b12 b13 b16
theorem t281 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787538 h r1 r4 r6 r10 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x6528 h b7 b8 b11 b12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x279826 h r1 r4 r8 r10 r14 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x10880 h b7 b9 b11 b13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164938 h r1 r3 r6 r10 r15 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t280 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x98642 h r1 r4 r6 r8 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197714 h r1 r4 r6 r10 r16 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x83090 h r1 r4 r7 r10 r14 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x13056 h b8 b9 b12 b13)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x98890 h r1 r3 r6 r9 r15 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x558150 h r1 r2 r6 r10 r15 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t279 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t280 h r1 r4 r6 r10 r15 r16 b11 b12 b13
  · exact t281 h r1 r4 r6 r10 r15 b11 b12 b13 b16
end A5.App.FQuadStar
