import A5AppFiveStarT08
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t402 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t403 h r1 r3 r5 r6 r8 r18 b0 b7 b9 b15 b17
  · exact t404 h r1 r3 r5 r8 r18 b0 b6 b7 b9 b15 b17
theorem t401 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b15:B 3 4) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x19584 h b7 b10 b11 b14)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x286760 h r3 r5 r13 r14 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x151564 h r2 r3 r12 r14 r17)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x155668 h r2 r4 r13 r14 r17)
  exact f1x1584 h b4 b5 b9 b10
theorem t400 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x17674 h r1 r3 r8 r10 r14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x132364 h r2 r3 r8 r10 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x460032 h r8 r10 r16 r17 r18)
  exact f1x66053 h b0 b2 b9 b16
theorem t399 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b15:B 3 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t400 h r1 r3 r8 r10 r13 r17 r18 b0 b7 b9 b11 b15
  · exact t401 h r1 r3 r8 r13 r17 r18 b0 b7 b9 b10 b11 b15
theorem t398 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x329738 h r1 r3 r11 r16 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657418 h r1 r3 r11 r17 r19)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x262482 h r1 r4 r6 r8 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x132364 h r2 r3 r8 r10 r17)
  exact f1x558208 h b7 b10 b15 b19
theorem t397 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t398 h r1 r3 r8 r11 r17 r18 b0 b7 b9 b15
  · exact t399 h r1 r3 r8 r17 r18 b0 b7 b9 b11 b15
theorem t396 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t397 h r1 r3 r8 r17 r18 b0 b7 b9 b15
  · exact t402 h r1 r3 r8 r18 b0 b7 b9 b15 b17
theorem t395 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x4882 h r1 r4 r8 r9 r12)
  exact f1x37056 h b6 b7 b12 b15
theorem t394 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x557092 h b2 b5 b15 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x16744 h r3 r5 r6 r8 r14)
  exact f1x811008 h b13 b14 b18 b19
theorem t393 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x524642 h r1 r5 r6 r8 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x525386 h r1 r3 r6 r10 r19)
  exact f1x1188 h b2 b5 b7 b10
theorem t392 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x262730 h r1 r3 r6 r9 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x305152 h b11 b13 b15 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x2380 h r2 r3 r6 r8 r11)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x294932 h b2 b4 b15 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x4882 h r1 r4 r8 r9 r12)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x110592 h b12 b13 b15 b16)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t393 h r1 r3 r4 r6 r8 r9 r11 r16 r19 b0 b2 b7 b12 b13 b15 b18
  · exact t394 h r1 r3 r4 r6 r8 r9 r11 r16 b0 b2 b7 b12 b13 b15 b18 b19
theorem t391 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x8970 h r1 r3 r8 r9 r13)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t392 h r1 r3 r6 r8 r9 b0 b7 b13 b15
  · exact t395 h r1 r3 r8 r9 b0 b6 b7 b13 b15
end A5.App.FFiveStar
