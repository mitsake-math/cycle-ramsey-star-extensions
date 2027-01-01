import A5AppFiveStarT30
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t138 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b7:B 1 3) (b11:B 2 3) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x98825 h r0 r3 r9 r15 r16)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x102418 h r1 r4 r12 r15 r16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x102976 h r6 r9 r12 r15 r16)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t139 h r0 r1 r5 r9 r12 r15 r16 b3 b4 b6 b7 b11 b18
  · exact t140 h r0 r1 r9 r12 r15 r16 b3 b4 b5 b6 b7 b11 b18
theorem t137 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b7:B 1 3) (b11:B 2 3) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266755 h r0 r1 r9 r12 r18)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t138 h r0 r1 r9 r12 r15 r16 b7 b11 b18
  · exact t141 h r0 r1 r9 r12 r15 b7 b11 b16 b18
theorem t136 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r15:R 3 4) (b11:B 2 3) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x36995 h r0 r1 r7 r12 r15)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t137 h r0 r1 r9 r12 r15 b7 b11
  · exact t144 h r0 r1 r12 r15 b7 b9 b11
theorem t135 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (b11:B 2 3) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t136 h r0 r1 r12 r15 b11
  · exact t149 h r0 r12 r15 b1 b11
theorem t134 (r0:R 0 1) (r12:R 2 4) (b11:B 2 3) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t135 h r0 r12 r15 b11
  · exact t174 h r0 r12 b11 b15
theorem t133 (r0:R 0 1) (b11:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t134 h r0 r12 b11
  · exact t209 h r0 b11 b12
theorem t132 (r0:R 0 1) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x396 h b2 b3 b7 b8)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x18593 h r0 r5 r7 r11 r14)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x85504 h r9 r10 r11 r14 r16)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x156288 h r7 r9 r13 r14 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t131 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b19:B 4 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x10757 h r0 r2 r9 r11 r13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x147525 h r0 r2 r6 r14 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x19461 h r0 r2 r10 r11 r14)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x18593 h r0 r5 r7 r11 r14)
  exact f1x655744 h b7 b8 b17 b19
theorem t130 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x540682 h b1 b3 b14 b19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t131 h r0 r2 r6 r9 r11 r14 b1 b3 b4 b8 b19
  · exact t132 h r0 r6 r9 r11 r14 b1 b2 b3 b4 b8 b19
theorem t129 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x10757 h r0 r2 r9 r11 r13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295429 h r0 r2 r9 r15 r18)
  exact f1x328064 h b7 b8 b16 b18
theorem t128 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x36995 h r0 r1 r7 r12 r15)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x10757 h r0 r2 r9 r11 r13)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x327692 h b2 b3 b16 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x297536 h r6 r9 r11 r15 r18)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147587 h r0 r1 r7 r14 r17)
  exact f1x540992 h b6 b8 b14 b19
theorem t127 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r11:R 2 3) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x68099 h r0 r1 r9 r11 r16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t128 h r0 r1 r7 r9 r11 r15 b3 b4 b8 b16 b19
  · exact t129 h r0 r1 r9 r11 r15 b3 b4 b7 b8 b16 b19
end A5.App.FFiveStar
