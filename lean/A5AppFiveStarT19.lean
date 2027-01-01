import A5AppFiveStarT18
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t282 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t283 h r1 r2 r3 r6 r7 r8 r9 b0 b4 b5 b11 b12 b15
  · exact t284 h r1 r2 r3 r6 r7 r8 b0 b4 b5 b9 b11 b12 b15
theorem t281 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x131298 h r1 r5 r6 r7 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x16612 h r2 r5 r6 r7 r14)
  exact f1x184320 h b12 b14 b15 b17
theorem t280 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t281 h r1 r2 r3 r5 r6 r7 r8 b0 b4 b11 b12 b15
  · exact t282 h r1 r2 r3 r6 r7 r8 b0 b4 b5 b11 b12 b15
theorem t279 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x65746 h r1 r4 r6 r7 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x8404 h r2 r4 r6 r7 r13)
  exact f1x110592 h b12 b13 b15 b16
theorem t278 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x2442 h r1 r3 r7 r8 r11)
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t279 h r1 r2 r3 r4 r6 r7 r8 b0 b11 b12 b15
  · exact t280 h r1 r2 r3 r6 r7 r8 b0 b4 b11 b12 b15
theorem t277 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x32970 h r1 r3 r6 r7 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x4300 h r2 r3 r6 r7 r12)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t278 h r1 r2 r3 r6 r7 r8 b0 b12 b15
  · exact t285 h r1 r2 r3 r6 r7 b0 b8 b12 b15
theorem t276 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t277 h r1 r2 r3 r6 r7 b0
  · exact t290 h r1 r2 r6 r7 b0 b3
theorem t275 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (b0:B 0 1) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t276 h r1 r2 r6 r7 b0
  · exact t305 h r1 r2 r7 b0 b6
theorem t274 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t275 h r1 r2 r7 b0
  · exact t320 h r1 r7 b0 b2
theorem t273 (r1:R 0 2) (b0:B 0 1) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t274 h r1 r7 b0
  · exact t347 h r1 b0 b7
theorem t272 (b0:B 0 1) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t273 h r1 b0
  · exact t412 h b0 b1
theorem t271 (r0:R 0 1) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x540931 h r0 r1 r8 r14 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x802834 h r1 r4 r14 r18 r19)
  exact f1x12312 h b3 b4 b12 b13
end A5.App.FFiveStar
