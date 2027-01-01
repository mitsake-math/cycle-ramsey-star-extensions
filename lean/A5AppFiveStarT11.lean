import A5AppFiveStarT10
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t378 (r1:R 0 2) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x106506 h r1 r3 r13 r15 r16)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x303110 h r1 r2 r13 r15 r18)
  exact f1x396 h b2 b3 b7 b8
theorem t377 (r1:R 0 2) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t378 h r1 r10 r13 r15 r16 r18 b0 b4 b7 b8
  · exact t379 h r1 r10 r15 r16 r18 b0 b4 b7 b8 b13
theorem t376 (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x106506 h r1 r3 r13 r15 r16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x5410 h r1 r5 r8 r10 r12)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x52480 h r8 r10 r11 r14 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x288000 h r8 r10 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x647168 h r13 r14 r15 r16 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t375 (r1:R 0 2) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x33094 h r1 r2 r6 r8 r15)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x106816 h r6 r8 r13 r15 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x102976 h r6 r9 r12 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x624128 h r9 r10 r15 r16 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297536 h r6 r9 r11 r15 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x52480 h r8 r10 r11 r14 r15)
  exact f1x811008 h b13 b14 b18 b19
theorem t374 (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t375 h r1 r6 r8 r10 r15 r16 b0 b4 b7
  · exact t376 h r1 r8 r10 r15 r16 b0 b4 b6 b7
theorem t373 (r1:R 0 2) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t374 h r1 r8 r10 r15 r16 b0 b4 b7
  · exact t377 h r1 r10 r15 r16 b0 b4 b7 b8
theorem t372 (r1:R 0 2) (r15:R 3 4) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t373 h r1 r10 r15 r16 b0 b4 b7
  · exact t382 h r1 r15 r16 b0 b4 b7 b10
theorem t371 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x33094 h r1 r2 r6 r8 r15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x33556 h r2 r4 r8 r9 r15)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x296978 h r1 r4 r11 r15 r18)
  exact f1x787968 h b9 b10 b18 b19
theorem t370 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x5410 h r1 r5 r8 r10 r12)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x34084 h r2 r5 r8 r10 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x263472 h r4 r5 r8 r10 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x17674 h r1 r3 r8 r10 r14)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x147648 h b6 b7 b14 b17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x8536 h r3 r4 r6 r8 r13)
  exact f1x811008 h b13 b14 b18 b19
theorem t369 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x655744 h b7 b8 b17 b19)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t370 h r1 r4 r5 r8 r10 r15 b0 b7 b17 b19
  · exact t371 h r1 r4 r5 r8 r15 b0 b7 b10 b17 b19
theorem t368 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x573446 h r1 r2 r14 r15 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x33094 h r1 r2 r6 r8 r15)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x6528 h b7 b8 b11 b12)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x45076 h r2 r4 r12 r13 r15)
  exact f1x10880 h b7 b9 b11 b13
theorem t367 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x525104 h r4 r5 r8 r9 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x6528 h b7 b8 b11 b12)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x536624 h r4 r5 r12 r13 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x73920 h b6 b7 b13 b16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x4696 h r3 r4 r6 r9 r12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x17008 h r4 r5 r6 r9 r14)
  exact f1x221184 h b13 b14 b16 b17
end A5.App.FFiveStar
