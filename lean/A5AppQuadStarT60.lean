import A5AppQuadStarT59
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t470 (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (r19:R 4 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t471 h r4 r5 r6 r17 r19 b10 b14
  · exact t474 h r4 r6 r17 r19 b5 b10 b14
theorem t469 (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t470 h r4 r6 r17 r19 b10 b14
  · exact t483 h r4 r6 r17 b10 b14 b19
theorem t468 (r4:R 0 5) (r6:R 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t469 h r4 r6 r17 b10 b14
  · exact t504 h r4 r6 b10 b14 b17
theorem t467 (r4:R 0 5) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t468 h r4 r6 b10 b14
  · exact t529 h r4 b6 b10 b14
theorem t466 (r4:R 0 5) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x33029 h b0 b2 b8 b15)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x802897 h r0 r4 r6 r14 r18 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x803331 h r0 r1 r9 r14 r18 r19)
  exact f1x198 h b1 b2 b6 b7
theorem t465 (r2:R 0 3) (r4:R 0 5) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x148052 h r2 r4 r6 r9 r14 r17)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x918021 h r0 r2 r9 r17 r18 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x804884 h r2 r4 r11 r14 r18 r19)
  exact f1x35136 h b6 b8 b11 b15
theorem t464 (r4:R 0 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x99072 h b8 b9 b15 b16)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t465 h r2 r4 r9 r14 r17 r18 r19 b7 b8 b10 b15 b16
  · exact t466 h r4 r9 r14 r17 r18 r19 b2 b7 b8 b10 b15 b16
theorem t463 (r4:R 0 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x32905 h b0 b3 b7 b15)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x213073 h r0 r4 r6 r14 r16 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x330 h b1 b3 b6 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x213507 h r0 r1 r9 r14 r16 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x725010 h r1 r4 r12 r16 r17 r19)
  exact f1x37056 h b6 b7 b12 b15
theorem t462 (r3:R 0 4) (r4:R 0 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x217112 h r3 r4 r12 r14 r16 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x608280 h r3 r4 r11 r14 r16 r19)
  exact f1x6528 h b7 b8 b11 b12
theorem t461 (r4:R 0 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t462 h r3 r4 r14 r16 r17 r19 b7 b8 b10 b15
  · exact t463 h r4 r14 r16 r17 r19 b3 b7 b8 b10 b15
theorem t460 (r4:R 0 5) (r14:R 2 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b15:B 3 4) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x165120 h b8 b10 b15 b17)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t461 h r4 r14 r16 r17 r19 b7 b8 b10 b15
  · exact t464 h r4 r14 r17 r19 b7 b8 b10 b15 b16
theorem t459 (r4:R 0 5) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x313392 h r4 r5 r11 r14 r15 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x297475 h r0 r1 r9 r11 r15 r18)
  exact f1x198144 h b9 b10 b16 b17
end A5.App.FQuadStar
