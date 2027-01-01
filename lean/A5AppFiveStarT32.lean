import A5AppFiveStarT31
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t126 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b19:B 4 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t127 h r0 r1 r9 r11 b3 b4 b8 b19
  · exact t130 h r0 r9 r11 b1 b3 b4 b8 b19
theorem t125 (r0:R 0 1) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b12:B 2 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x10757 h r0 r2 r9 r11 r13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x142848 h r9 r10 r11 r13 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x396 h b2 b3 b7 b8)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x20520 h b3 b5 b12 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x91264 h r7 r10 r13 r14 r16)
  exact f1x196656 h b4 b5 b16 b17
theorem t124 (r0:R 0 1) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x529411 h r0 r1 r10 r12 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x531584 h r7 r10 r11 r12 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x538112 h r9 r10 r12 r13 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x560192 h r6 r10 r11 r15 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x19461 h r0 r2 r10 r11 r14)
  exact f1x24624 h b4 b5 b13 b14
theorem t123 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t124 h r0 r9 r10 r11 r12 r19 b3 b4 b5 b8
  · exact t125 h r0 r9 r10 r11 r19 b3 b4 b5 b8 b12
theorem t122 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133217 h r0 r5 r6 r11 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x528481 h r0 r5 r6 r12 r19)
  exact f1x266258 h b1 b4 b12 b18
theorem t121 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x68099 h r0 r1 r9 r11 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x559138 h r1 r5 r11 r15 r19)
  exact f1x98328 h b3 b4 b15 b16
theorem t120 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x786977 h r0 r5 r9 r18 r19)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t121 h r0 r1 r5 r9 r11 r19 b3 b4 b8 b18
  · exact t122 h r0 r5 r9 r11 r19 b1 b3 b4 b8 b18
theorem t119 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t120 h r0 r5 r9 r11 r19 b3 b4 b8
  · exact t123 h r0 r9 r11 r19 b3 b4 b5 b8
theorem t118 (r0:R 0 1) (r11:R 2 3) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t119 h r0 r9 r11 r19 b3 b4 b8
  · exact t126 h r0 r9 r11 b3 b4 b8 b19
theorem t117 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x330 h b1 b3 b6 b8)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270656 h b6 b8 b13 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x10385 h r0 r4 r7 r11 r13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x141360 h r4 r5 r11 r13 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x10757 h r0 r2 r9 r11 r13)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x147648 h b6 b7 b14 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x90148 h r2 r5 r13 r14 r16)
  exact f1x328064 h b7 b8 b16 b18
theorem t116 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67665 h r0 r4 r6 r11 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133217 h r0 r5 r6 r11 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x2644 h r2 r4 r6 r9 r11)
  exact f1x198144 h b9 b10 b16 b17
theorem t115 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t116 h r0 r4 r5 r6 r11 b3 b8 b10 b18
  · exact t117 h r0 r4 r5 r11 b3 b6 b8 b10 b18
end A5.App.FFiveStar
