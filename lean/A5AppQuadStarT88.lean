import A5AppQuadStarT87
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t134 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b5:B 0 6) (b6:B 1 2) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x16481 h b0 b5 b6 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x41610 h r1 r3 r7 r9 r13 r15)
  exact f1x266816 h b6 b9 b12 b18
theorem t133 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b5:B 0 6) (b6:B 1 2) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x50314 h r1 r3 r7 r10 r14 r15)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x25748 h r2 r4 r7 r10 r13 r14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x320640 h r7 r10 r13 r14 r15 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x524577 h b0 b5 b8 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x45201 h r0 r4 r7 r12 r13 r15)
  exact f1x528418 h b1 b5 b12 b19
theorem t132 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x41176 h r3 r4 r6 r7 r13 r15)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t133 h r3 r4 r7 r10 r13 r14 r15 b5 b6 b17 b19
  · exact t134 h r3 r4 r7 r10 r13 r15 b5 b6 b14 b17 b19
theorem t131 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t132 h r3 r4 r7 r10 r13 r15 b5 b17 b19
  · exact t135 h r4 r7 r10 r13 r15 b3 b5 b17 b19
theorem t130 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t131 h r4 r7 r10 r13 r15 b5 b17 b19
  · exact t136 h r4 r10 r13 r15 b5 b7 b17 b19
theorem t129 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b7:B 1 3) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x147648 h b6 b7 b14 b17)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x655744 h b7 b8 b17 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x99632 h r4 r5 r8 r10 r15 r16)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x36130 h r1 r5 r8 r10 r11 r15)
  exact f1x661504 h b11 b12 b17 b19
theorem t128 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11440 h r4 r5 r7 r10 r11 r13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x296112 h r4 r5 r7 r10 r15 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x661504 h b11 b12 b17 b19)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x38050 h r1 r5 r7 r10 r12 r15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x37988 h r2 r5 r6 r10 r12 r15)
  exact f1x540992 h b6 b8 b14 b19
theorem t127 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t128 h r4 r5 r7 r10 r13 r15 b14 b17 b19
  · exact t129 h r4 r5 r10 r13 r15 b7 b14 b17 b19
theorem t126 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b7:B 1 3) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x655744 h b7 b8 b17 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x99632 h r4 r5 r8 r10 r15 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x50438 h r1 r2 r8 r10 r14 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x319524 h r2 r5 r13 r14 r15 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t125 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x25748 h r2 r4 r7 r10 r13 r14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11440 h r4 r5 r7 r10 r11 r13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x296112 h r4 r5 r7 r10 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x41176 h r3 r4 r6 r7 r13 r15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x50314 h r1 r3 r7 r10 r14 r15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x122920 h r3 r5 r13 r14 r15 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t124 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t125 h r4 r5 r7 r10 r13 r14 r15 b17 b19
  · exact t126 h r4 r5 r10 r13 r14 r15 b7 b17 b19
theorem t123 (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t124 h r4 r5 r10 r13 r14 r15 b17 b19
  · exact t127 h r4 r5 r10 r13 r15 b14 b17 b19
end A5.App.FQuadStar
