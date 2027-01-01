import A5AppFiveStarT00
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t498 (r2:R 0 3) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542732 h r2 r3 r11 r14 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x51240 h r3 r5 r11 r14 r15)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x2380 h r2 r3 r6 r8 r11)
  exact f1x524577 h b0 b5 b8 b19
theorem t497 (r3:R 0 4) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t498 h r2 r3 r11 r14 r16 b0 b1 b4 b7 b10
  · exact t499 h r3 r11 r14 r16 b0 b1 b2 b4 b7 b10
theorem t496 (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272396 h r2 r3 r11 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x77836 h r2 r3 r12 r13 r16)
  exact f1x266258 h b1 b4 b12 b18
theorem t495 (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x5224 h r3 r5 r6 r10 r12)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x169024 h r6 r10 r12 r15 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x205888 h r6 r10 r13 r16 r17)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x213568 h r6 r9 r14 r16 r17)
  exact f1x24624 h b4 b5 b13 b14
theorem t494 (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x2380 h r2 r3 r6 r8 r11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x330048 h r6 r8 r11 r16 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x72448 h r8 r9 r11 r12 r16)
  exact f1x266258 h b1 b4 b12 b18
theorem t493 (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t494 h r3 r6 r8 r10 r11 r16 b0 b1 b4 b7
  · exact t495 h r3 r6 r10 r11 r16 b0 b1 b4 b7 b8
theorem t492 (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t493 h r3 r6 r10 r11 r16 b0 b1 b4 b7
  · exact t496 h r3 r10 r11 r16 b0 b1 b4 b6 b7
theorem t491 (r3:R 0 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t492 h r3 r10 r11 r16 b0 b1 b4 b7
  · exact t497 h r3 r11 r16 b0 b1 b4 b7 b10
theorem t490 (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x198 h b1 b2 b6 b7)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x16744 h r3 r5 r6 r8 r14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x17008 h r4 r5 r6 r9 r14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x137256 h r3 r5 r11 r12 r17)
  exact f1x4355 h b0 b1 b8 b12
theorem t489 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542732 h r2 r3 r11 r14 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x43032 h r3 r4 r11 r13 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x51240 h r3 r5 r11 r14 r15)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x2644 h r2 r4 r6 r9 r11)
  exact f1x1122 h b1 b5 b6 b10
theorem t488 (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t489 h r2 r3 r4 r11 r14 b0 b1 b7 b10
  · exact t490 h r3 r4 r11 r14 b0 b1 b2 b7 b10
theorem t487 (r3:R 0 4) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b7:B 1 3) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x132628 h r2 r4 r9 r10 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x198 h b1 b2 b6 b7)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x4696 h r3 r4 r6 r9 r12)
  exact f1x528418 h b1 b5 b12 b19
end A5.App.FFiveStar
