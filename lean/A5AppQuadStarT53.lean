import A5AppQuadStarT52
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t554 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r19:R 4 6) (b6:B 1 2) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t555 h r1 r4 r7 r8 r11 r15 r19 b6 b10 b12 b14 b17
  · exact t556 h r4 r7 r8 r11 r15 r19 b1 b6 b10 b12 b14 b17
theorem t553 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x917649 h r0 r4 r7 r17 r18 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x393648 h r4 r5 r7 r8 r17 r18)
  exact f1x16481 h b0 b5 b6 b14
theorem t552 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x656148 h r2 r4 r8 r9 r17 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x656024 h r3 r4 r7 r9 r17 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4169 h b0 b3 b6 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x917649 h r0 r4 r7 r17 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x721169 h r0 r4 r8 r16 r17 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t551 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t552 h r4 r7 r8 r9 r17 r19 b6 b10 b12 b14
  · exact t553 h r4 r7 r8 r17 r19 b6 b9 b10 b12 b14
theorem t550 (r4:R 0 5) (r7:R 1 3) (b6:B 1 2) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x21760 h b8 b10 b12 b14)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t551 h r4 r7 r8 r17 r19 b6 b10 b12 b14
  · exact t554 h r4 r7 r8 r19 b6 b10 b12 b14 b17
theorem t549 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12692 h r2 r4 r7 r8 r12 r13)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540992 h b6 b8 b14 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x796708 h r2 r5 r11 r13 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x602148 h r2 r5 r12 r13 r16 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t548 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x135586 h r1 r5 r7 r8 r12 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x176176 h r4 r5 r12 r13 r15 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x667668 h r2 r4 r12 r13 r17 r19)
  exact f1x540992 h b6 b8 b14 b19
theorem t547 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x26112 h b9 b10 b13 b14)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t548 h r1 r4 r5 r7 r12 r13 r17 b0 b6 b9 b10 b14
  · exact t549 h r1 r4 r5 r7 r12 r13 b0 b6 b9 b10 b14 b17
theorem t546 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x35136 h b6 b8 b11 b15)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x6808 h r3 r4 r7 r9 r11 r12)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x596016 h r4 r5 r11 r12 r16 r19)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270656 h b6 b8 b13 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x139938 h r1 r5 r7 r9 r13 r17)
  exact f1x165120 h b8 b10 b15 b17
theorem t545 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x70034 h r1 r4 r7 r8 r12 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x135586 h r1 r5 r7 r8 r12 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x12692 h r2 r4 r7 r8 r12 r13)
  exact f1x221184 h b13 b14 b16 b17
theorem t544 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x37522 h r1 r4 r7 r9 r12 r15)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t545 h r1 r4 r5 r7 r8 r9 r12 b0 b6 b10 b14 b15
  · exact t546 h r1 r4 r5 r7 r9 r12 b0 b6 b8 b10 b14 b15
theorem t543 (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t544 h r1 r4 r5 r7 r9 r12 b0 b6 b10 b14
  · exact t547 h r1 r4 r5 r7 r12 b0 b6 b9 b10 b14
end A5.App.FQuadStar
