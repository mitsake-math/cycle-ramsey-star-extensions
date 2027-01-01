import A5AppQuadStarT70
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t338 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t339 h r4 r7 r8 r14 r17 b0 b9 b10
  · exact t342 h r4 r7 r14 r17 b0 b8 b9 b10
theorem t337 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x917649 h r0 r4 r7 r17 r18 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t336 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x659587 h r0 r1 r7 r12 r17 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t335 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x268433 h r0 r4 r7 r11 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x917649 h r0 r4 r7 r17 r18 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x413716 h r2 r4 r12 r14 r17 r18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x459041 h r0 r5 r8 r16 r17 r18)
  exact f1x1122 h b1 b5 b6 b10
theorem t334 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x151689 h r0 r3 r7 r12 r14 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t335 h r0 r4 r7 r12 r14 r17 r18 b3 b6 b9 b10 b13
  · exact t336 h r0 r4 r7 r12 r14 r17 b3 b6 b9 b10 b13 b18
theorem t333 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t334 h r0 r4 r7 r12 r14 r17 b6 b9 b10 b13
  · exact t337 h r0 r4 r7 r14 r17 b6 b9 b10 b12 b13
theorem t332 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b9:B 1 5) (b10:B 1 6) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x13056 h b8 b9 b12 b13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x278896 h r4 r5 r6 r8 r14 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295122 h r1 r4 r6 r7 r15 r18)
  exact f1x110592 h b12 b13 b15 b16
theorem t331 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x268433 h r0 r4 r7 r11 r12 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x266452 h r2 r4 r6 r7 r12 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x151689 h r0 r3 r7 r12 r14 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x557092 h b2 b5 b15 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x135586 h r1 r5 r7 r8 r12 r17)
  exact f1x99072 h b8 b9 b15 b16
theorem t330 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x787968 h b9 b10 b18 b19)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t331 h r0 r4 r6 r7 r12 r14 r17 r18 b9 b10 b13 b16 b19
  · exact t332 h r0 r4 r6 r7 r14 r17 r18 b9 b10 b12 b13 b16 b19
theorem t329 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b3:B 0 4) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x573571 h r0 r1 r7 r14 r15 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x659587 h r0 r1 r7 r12 r17 r19)
  exact f1x110592 h b12 b13 b15 b16
theorem t328 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x180297 h r0 r3 r6 r14 r15 r17)
  exact f1x305152 h b11 b13 b15 b18
theorem t327 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x802897 h r0 r4 r6 r14 r18 r19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t328 h r0 r3 r4 r6 r7 r14 r17 r19 b9 b10 b13 b16 b18
  · exact t329 h r0 r4 r6 r7 r14 r17 r19 b3 b9 b10 b13 b16 b18
end A5.App.FQuadStar
