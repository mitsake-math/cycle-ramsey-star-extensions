import A5AppQuadStarT66
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t386 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x165120 h b8 b10 b15 b17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x41176 h r3 r4 r6 r7 r13 r15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x35416 h r3 r4 r6 r9 r11 r15)
  exact f1x13056 h b8 b9 b12 b13
theorem t385 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67928 h r3 r4 r6 r8 r11 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x10648 h r3 r4 r7 r8 r11 r13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x18856 h r3 r5 r7 r8 r11 r14)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264594 h r1 r4 r7 r8 r11 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t384 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t385 h r3 r4 r6 r7 r8 r11 r14 b10 b12 b17 b19
  · exact t386 h r3 r4 r6 r7 r11 r14 b8 b10 b12 b17 b19
theorem t383 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (b10:B 1 6) (b12:B 2 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x529472 h b6 b10 b12 b19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t384 h r3 r4 r6 r7 r11 r14 b10 b12 b17 b19
  · exact t387 h r4 r6 r7 r11 r14 b3 b10 b12 b17 b19
theorem t382 (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x118832 h r4 r5 r12 r14 r15 r16)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x49384 h r3 r5 r6 r7 r14 r15)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x6808 h r3 r4 r7 r9 r11 r12)
  exact f1x198144 h b9 b10 b16 b17
theorem t381 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268433 h r0 r4 r7 r11 r12 r18)
  exact f1x270656 h b6 b8 b13 b18
theorem t380 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b5:B 0 6) (b8:B 1 4) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102481 h r0 r4 r6 r12 r15 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x198144 h b9 b10 b16 b17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x37460 h r2 r4 r6 r9 r12 r15)
  exact f1x73734 h b1 b2 b13 b16
theorem t379 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t380 h r0 r3 r4 r6 r7 r12 r14 r15 b5 b8 b10 b13 b17 b19
  · exact t381 h r0 r3 r4 r7 r12 r14 r15 b5 b6 b8 b10 b13 b17 b19
theorem t378 (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x165120 h b8 b10 b15 b17)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t379 h r0 r4 r7 r12 r14 r15 b8 b10 b17 b19
  · exact t382 h r4 r7 r12 r14 r15 b0 b8 b10 b17 b19
theorem t377 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (b2:B 0 3) (b10:B 1 6) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x198144 h b9 b10 b16 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x6808 h r3 r4 r7 r9 r11 r12)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x21296 h r4 r5 r8 r9 r12 r14)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x37522 h r1 r4 r7 r9 r12 r15)
  exact f1x557092 h b2 b5 b15 b19
theorem t376 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x70034 h r1 r4 r7 r8 r12 r16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x69848 h r3 r4 r6 r7 r12 r16)
  exact f1x134208 h b6 b10 b11 b17
theorem t375 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (b2:B 0 3) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x132101 h b0 b2 b10 b17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t376 h r0 r3 r4 r7 r8 r12 r14 r16 b2 b10 b17 b19
  · exact t377 h r0 r3 r4 r7 r8 r12 r14 b2 b10 b16 b17 b19
end A5.App.FQuadStar
