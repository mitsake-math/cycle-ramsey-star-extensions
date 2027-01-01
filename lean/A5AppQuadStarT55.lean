import A5AppQuadStarT54
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t530 (r4:R 0 5) (r7:R 1 3) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t531 h r4 r7 r12 b6 b10 b14
  · exact t550 h r4 r7 b6 b10 b12 b14
theorem t529 (r4:R 0 5) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t530 h r4 r7 b6 b10 b14
  · exact t557 h r4 b6 b7 b10 b14
theorem t528 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (b2:B 0 3) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1188 h b2 b5 b7 b10)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x529008 h r4 r5 r6 r9 r12 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t527 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (b2:B 0 3) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x557092 h b2 b5 b15 b19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x10648 h r3 r4 r7 r8 r11 r13)
  exact f1x575488 h b11 b14 b15 b19
theorem t526 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x537121 h r0 r5 r9 r12 r13 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268433 h r0 r4 r7 r11 r12 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x10648 h r3 r4 r7 r8 r11 r13)
  exact f1x327692 h b2 b3 b16 b18
theorem t525 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b2:B 0 3) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x70034 h r1 r4 r7 r8 r12 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x198144 h b9 b10 b16 b17)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x221184 h b13 b14 b16 b17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t526 h r0 r1 r4 r6 r7 r8 r9 r12 r13 r19 b2 b10 b14 b15 b16 b17
  · exact t527 h r0 r1 r4 r6 r7 r8 r9 r12 r13 b2 b10 b14 b15 b16 b17 b19
theorem t524 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (b2:B 0 3) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x132101 h b0 b2 b10 b17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t525 h r0 r1 r4 r6 r7 r8 r12 b2 b10 b14 b15 b17
  · exact t528 h r0 r1 r4 r6 r8 r12 b2 b7 b10 b14 b15 b17
theorem t523 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264532 h r2 r4 r6 r8 r11 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x6932 h r2 r4 r8 r9 r11 r12)
  exact f1x295552 h b7 b9 b15 b18
theorem t522 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266452 h r2 r4 r6 r7 r12 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x12692 h r2 r4 r7 r8 r12 r13)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x6932 h r2 r4 r8 r9 r11 r12)
  exact f1x305152 h b11 b13 b15 b18
theorem t521 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t522 h r2 r4 r6 r7 r8 r12 b10 b14 b15 b17
  · exact t523 h r2 r4 r6 r8 r12 b7 b10 b14 b15 b17
theorem t520 (r4:R 0 5) (r6:R 1 2) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x165120 h b8 b10 b15 b17)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t521 h r2 r4 r6 r8 r12 b10 b14 b15 b17
  · exact t524 h r4 r6 r8 r12 b2 b10 b14 b15 b17
theorem t519 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x630818 h r1 r5 r13 r15 r16 r19)
  exact f1x655744 h b7 b8 b17 b19
end A5.App.FQuadStar
