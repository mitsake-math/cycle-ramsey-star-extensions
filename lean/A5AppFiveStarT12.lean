import A5AppFiveStarT11
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t366 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b17:B 3 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x559138 h r1 r5 r11 r15 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x622640 h r4 r5 r15 r16 r19)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t367 h r1 r4 r5 r9 r15 r19 b0 b7 b11 b16 b17
  · exact t368 h r1 r4 r5 r15 r19 b0 b7 b9 b11 b16 b17
theorem t365 (r1:R 0 2) (r4:R 0 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t366 h r1 r4 r5 r15 r19 b0 b7 b17
  · exact t369 h r1 r4 r5 r15 b0 b7 b17 b19
theorem t364 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x132628 h r2 r4 r9 r10 r17)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x34084 h r2 r5 r8 r10 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x167970 h r1 r5 r12 r15 r17)
  exact f1x6528 h b7 b8 b11 b12
theorem t363 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x132166 h r1 r2 r6 r10 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x169024 h r6 r10 r12 r15 r17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x525386 h r1 r3 r6 r10 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x9328 h r4 r5 r6 r10 r13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x426032 h r4 r5 r15 r17 r18)
  exact f1x811008 h b13 b14 b18 b19
theorem t362 (r1:R 0 2) (r4:R 0 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x19584 h b7 b10 b11 b14)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t363 h r1 r4 r6 r10 r15 r17 b0 b7 b11 b14
  · exact t364 h r1 r4 r10 r15 r17 b0 b6 b7 b11 b14
theorem t361 (r1:R 0 2) (r4:R 0 5) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x43032 h r3 r4 r11 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657418 h r1 r3 r11 r17 r19)
  exact f1x811008 h b13 b14 b18 b19
theorem t360 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x21760 h b8 b10 b12 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x132166 h r1 r2 r6 r10 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x560192 h r6 r10 r11 r15 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x43032 h r3 r4 r11 r13 r15)
  exact f1x811008 h b13 b14 b18 b19
theorem t359 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x33094 h r1 r2 r6 r8 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657728 h r6 r8 r11 r17 r19)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x811008 h b13 b14 b18 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x8536 h r3 r4 r6 r8 r13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x141360 h r4 r5 r11 r13 r17)
  exact f1x20520 h b3 b5 b12 b14
theorem t358 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t359 h r1 r4 r6 r8 r11 r15 r17 b0 b7 b12 b14 b18
  · exact t360 h r1 r4 r6 r11 r15 r17 b0 b7 b8 b12 b14 b18
theorem t357 (r1:R 0 2) (r4:R 0 5) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t358 h r1 r4 r6 r11 r15 r17 b0 b7 b12 b14 b18
  · exact t361 h r1 r4 r11 r15 r17 b0 b6 b7 b12 b14 b18
theorem t356 (r1:R 0 2) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b14:B 2 6) (b18:B 4 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102418 h r1 r4 r12 r15 r16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x167970 h r1 r5 r12 r15 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x169024 h r6 r10 r12 r15 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x33094 h r1 r2 r6 r8 r15)
  exact f1x328064 h b7 b8 b16 b18
theorem t355 (r1:R 0 2) (r4:R 0 5) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x296978 h r1 r4 r11 r15 r18)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t356 h r1 r4 r11 r12 r15 r17 b0 b7 b14 b18
  · exact t357 h r1 r4 r11 r15 r17 b0 b7 b12 b14 b18
end A5.App.FFiveStar
