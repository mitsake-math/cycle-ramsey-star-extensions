import A5AppQuadStarT65
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t398 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t399 h r4 r6 r8 r14 r17 b7 b9 b10
  · exact t404 h r4 r8 r14 r17 b6 b7 b9 b10
theorem t397 (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x529472 h b6 b10 b12 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x21296 h r4 r5 r8 r9 r12 r14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x217856 h r8 r9 r12 r14 r16 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x6932 h r2 r4 r8 r9 r11 r12)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x151813 h r0 r2 r8 r12 r14 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x413716 h r2 r4 r12 r14 r17 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x73920 h b6 b7 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41734 h r1 r2 r8 r9 r13 r15)
  exact f1x558208 h b7 b10 b15 b19
theorem t396 (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x541458 h r1 r4 r8 r9 r14 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x656148 h r2 r4 r8 r9 r17 r19)
  exact f1x198 h b1 b2 b6 b7
theorem t395 (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t396 h r4 r8 r9 r14 r17 r19 b6 b7 b10
  · exact t397 h r4 r8 r9 r14 r17 b6 b7 b10 b19
theorem t394 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x148052 h r2 r4 r6 r9 r14 r17)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x133744 h r4 r5 r6 r9 r11 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x21296 h r4 r5 r8 r9 r12 r14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x278896 h r4 r5 r6 r8 r14 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x164656 h r4 r5 r8 r9 r15 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x197218 h r1 r5 r6 r9 r16 r17)
  exact f1x333824 h b11 b12 b16 b18
theorem t393 (r4:R 0 5) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t394 h r4 r6 r8 r9 r14 r17 b7 b10
  · exact t395 h r4 r8 r9 r14 r17 b6 b7 b10
theorem t392 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (r17:R 3 6) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t393 h r4 r8 r9 r14 r17 b7 b10
  · exact t398 h r4 r8 r14 r17 b7 b9 b10
theorem t391 (r4:R 0 5) (r8:R 1 4) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t392 h r4 r8 r14 r17 b7 b10
  · exact t417 h r4 r8 r14 b7 b10 b17
theorem t390 (r4:R 0 5) (r14:R 2 6) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t391 h r4 r8 r14 b7 b10
  · exact t438 h r4 r14 b7 b8 b10
theorem t389 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x19120 h r4 r5 r7 r9 r11 r14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x82160 h r4 r5 r6 r7 r14 r16)
  exact f1x198144 h b9 b10 b16 b17
theorem t388 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (b3:B 0 4) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264532 h r2 r4 r6 r8 r11 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x787968 h b9 b10 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x19120 h r4 r5 r7 r9 r11 r14)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x35602 h r1 r4 r8 r9 r11 r15)
  exact f1x163880 h b3 b5 b15 b17
theorem t387 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (b3:B 0 4) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x525321 h b0 b3 b10 b19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t388 h r0 r2 r4 r6 r7 r8 r11 r14 b3 b10 b12 b17 b19
  · exact t389 h r0 r2 r4 r6 r7 r11 r14 b3 b8 b10 b12 b17 b19
end A5.App.FQuadStar
