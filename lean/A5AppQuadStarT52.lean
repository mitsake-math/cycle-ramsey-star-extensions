import A5AppQuadStarT51
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t566 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x164656 h r4 r5 r8 r9 r15 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x176176 h r4 r5 r12 r13 r15 r17)
  exact f1x26112 h b9 b10 b13 b14
theorem t565 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x43281 h r0 r4 r8 r11 r13 r15)
  exact f1x73920 h b6 b7 b13 b16
theorem t564 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x529472 h b6 b10 b12 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x558208 h b7 b10 b15 b19)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t565 h r0 r4 r8 r11 r12 r15 r17 b6 b7 b10 b14 b19
  · exact t566 h r4 r8 r11 r12 r15 r17 b0 b6 b7 b10 b14 b19
theorem t563 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x721169 h r0 r4 r8 r16 r17 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x596016 h r4 r5 r11 r12 r16 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x197416 h r3 r5 r8 r9 r16 r17)
  exact f1x26112 h b9 b10 b13 b14
theorem t562 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x667668 h r2 r4 r12 r13 r17 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x919570 h r1 r4 r11 r17 r18 r19)
  exact f1x262665 h b0 b3 b9 b18
theorem t561 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43281 h r0 r4 r8 r11 r13 r15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x657667 h r0 r1 r8 r11 r17 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x721169 h r0 r4 r8 r16 r17 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272645 h r0 r2 r8 r11 r13 r18)
  exact f1x295552 h b7 b9 b15 b18
theorem t560 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x665624 h r3 r4 r11 r13 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x666368 h r8 r9 r11 r13 r17 r19)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t561 h r0 r4 r8 r11 r13 r17 r19 b3 b6 b7 b9 b10 b14
  · exact t562 h r4 r8 r11 r13 r17 r19 b0 b3 b6 b7 b9 b10 b14
theorem t559 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t560 h r4 r8 r11 r13 r17 r19 b6 b7 b10 b14
  · exact t563 h r4 r8 r11 r17 r19 b6 b7 b10 b13 b14
theorem t558 (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t559 h r4 r8 r11 r17 r19 b6 b7 b10 b14
  · exact t564 h r4 r8 r11 r17 b6 b7 b10 b14 b19
theorem t557 (r4:R 0 5) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t558 h r4 r8 r11 r17 b6 b7 b10 b14
  · exact t567 h r4 r11 r17 b6 b7 b8 b10 b14
theorem t556 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r19:R 4 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x17411 h b0 b1 b10 b14)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x43281 h r0 r4 r8 r11 r13 r15)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1122 h b1 b5 b6 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x557744 h r4 r5 r7 r9 r15 r19)
  exact f1x26112 h b9 b10 b13 b14
theorem t555 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r19:R 4 6) (b6:B 1 2) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264594 h r1 r4 r7 r8 r11 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x35602 h r1 r4 r8 r9 r11 r15)
  exact f1x266816 h b6 b9 b12 b18
end A5.App.FQuadStar
