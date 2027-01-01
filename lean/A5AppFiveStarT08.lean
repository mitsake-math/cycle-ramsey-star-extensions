import A5AppFiveStarT07
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t414 (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t415 h r7 r9 r12 b0 b1
  · exact t438 h r7 r12 b0 b1 b9
theorem t413 (r7:R 1 3) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t414 h r7 r12 b0 b1
  · exact t455 h r7 b0 b1 b12
theorem t412 (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t413 h r7 b0 b1
  · exact t478 h b0 b1 b7
theorem t411 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x99072 h b8 b9 b15 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x262730 h r1 r3 r6 r9 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x35136 h b6 b8 b11 b15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x268308 h r2 r4 r11 r12 r18)
  exact f1x37056 h b6 b7 b12 b15
theorem t410 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x558208 h b7 b10 b15 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x67108 h r2 r5 r9 r10 r16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329738 h r1 r3 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331782 h r1 r2 r12 r16 r18)
  exact f1x6528 h b7 b8 b11 b12
theorem t409 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x852004 h r2 r5 r16 r18 r19)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x66118 h r1 r2 r6 r9 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x67108 h r2 r5 r9 r10 r16)
  exact f1x165120 h b8 b10 b15 b17
theorem t408 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x657418 h r1 r3 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x659462 h r1 r2 r12 r17 r19)
  exact f1x6528 h b7 b8 b11 b12
theorem t407 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t408 h r1 r2 r3 r16 r17 r19 b0 b7 b8 b15
  · exact t409 h r1 r2 r3 r16 r19 b0 b7 b8 b15 b17
theorem t406 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t407 h r1 r2 r3 r16 r19 b0 b7 b8 b15
  · exact t410 h r1 r2 r3 r16 b0 b7 b8 b15 b19
theorem t405 (r1:R 0 2) (r3:R 0 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t406 h r1 r2 r3 r16 b0 b7 b8 b15
  · exact t411 h r1 r2 r3 b0 b7 b8 b15 b16
theorem t404 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x5410 h r1 r5 r8 r10 r12)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x331782 h r1 r2 r12 r16 r18)
  exact f1x198144 h b9 b10 b16 b17
theorem t403 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x262482 h r1 r4 r6 r8 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x524642 h r1 r5 r6 r8 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x16744 h r3 r5 r6 r8 r14)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329738 h r1 r3 r11 r16 r18)
  exact f1x575488 h b11 b14 b15 b19
end A5.App.FFiveStar
