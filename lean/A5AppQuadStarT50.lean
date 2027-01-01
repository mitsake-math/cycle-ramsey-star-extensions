import A5AppQuadStarT49
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t590 (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t591 h r1 r5 r9 r10 r13 r16 r18 b0 b4
  · exact t592 h r5 r9 r10 r13 r16 r18 b0 b1 b4
theorem t589 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t590 h r5 r9 r10 r13 r16 r18 b0 b4
  · exact t601 h r5 r9 r13 r16 r18 b0 b4 b10
theorem t588 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x147648 h b6 b7 b14 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x77961 h r0 r3 r7 r12 r13 r16)
  exact f1x661504 h b11 b12 b17 b19
theorem t587 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331845 h r0 r2 r6 r12 r16 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t586 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t587 h r0 r2 r3 r5 r6 r9 r13 r16 r18 b1 b4 b14 b17 b19
  · exact t588 h r0 r2 r3 r5 r9 r13 r16 r18 b1 b4 b6 b14 b17 b19
theorem t585 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x575488 h b11 b14 b15 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x69154 h r1 r5 r9 r10 r11 r16)
  exact f1x165120 h b8 b10 b15 b17
theorem t584 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x106755 h r0 r1 r8 r13 r15 r16)
  exact f1x655744 h b7 b8 b17 b19
theorem t583 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t584 h r0 r1 r5 r9 r13 r15 r16 r18 b4 b14 b17 b19
  · exact t585 h r0 r1 r5 r9 r13 r16 r18 b4 b14 b15 b17 b19
theorem t582 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t583 h r0 r1 r5 r9 r13 r16 r18 b4 b14 b17 b19
  · exact t586 h r0 r5 r9 r13 r16 r18 b1 b4 b14 b17 b19
theorem t581 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x794721 h r0 r5 r6 r13 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537121 h r0 r5 r9 r12 r13 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x852129 h r0 r5 r7 r16 r18 r19)
  exact f1x147648 h b6 b7 b14 b17
theorem t580 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t581 h r0 r5 r9 r13 r16 r18 r19 b4 b14 b17
  · exact t582 h r0 r5 r9 r13 r16 r18 b4 b14 b17 b19
theorem t579 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b14:B 2 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x204897 h r0 r5 r6 r13 r16 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x141857 h r0 r5 r9 r11 r13 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x459041 h r0 r5 r8 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x426529 h r0 r5 r9 r15 r17 r18)
  exact f1x35136 h b6 b8 b11 b15
end A5.App.FQuadStar
