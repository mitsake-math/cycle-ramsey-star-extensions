import A5AppFiveStarT33
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t102 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b14:B 2 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67665 h r0 r4 r6 r11 r16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x3172 h r2 r5 r6 r10 r11)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x36933 h r0 r2 r6 r12 r15)
  exact f1x99072 h b8 b9 b15 b16
theorem t101 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b3:B 0 4) (b8:B 1 4) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x10385 h r0 r4 r7 r11 r13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25617 h r0 r4 r10 r13 r14)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x10757 h r0 r2 r9 r11 r13)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t102 h r0 r2 r4 r6 r10 r11 r13 b3 b7 b8 b9 b14
  · exact t103 h r0 r2 r4 r10 r11 r13 b3 b6 b7 b8 b9 b14
theorem t100 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t101 h r0 r4 r10 r11 r13 b3 b8
  · exact t104 h r0 r4 r10 r11 b3 b8 b13
theorem t99 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t100 h r0 r4 r10 r11 b3 b8
  · exact t109 h r0 r4 r11 b3 b8 b10
theorem t98 (r0:R 0 1) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t99 h r0 r4 r11 b3 b8
  · exact t118 h r0 r11 b3 b4 b8
theorem t97 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x12312 h b3 b4 b12 b13)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x787473 h r0 r4 r10 r18 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67665 h r0 r4 r6 r11 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x657728 h r6 r8 r11 r17 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x2644 h r2 r4 r6 r9 r11)
  exact f1x198144 h b9 b10 b16 b17
theorem t96 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b13:B 2 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x6405 h r0 r2 r8 r11 r12)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x330048 h r6 r8 r11 r16 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x72448 h r8 r9 r11 r12 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295057 h r0 r4 r7 r15 r18)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197649 h r0 r4 r10 r16 r17)
  exact f1x163880 h b3 b5 b15 b17
theorem t95 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b13:B 2 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t96 h r0 r8 r11 r12 r18 b1 b3 b5 b13
  · exact t97 h r0 r8 r11 r18 b1 b3 b5 b12 b13
theorem t94 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x330048 h r6 r8 r11 r16 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18593 h r0 r5 r7 r11 r14)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x164129 h r0 r5 r8 r15 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x197153 h r0 r5 r9 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x460032 h r8 r10 r16 r17 r18)
  exact f1x26112 h b9 b10 b13 b14
theorem t93 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b13:B 2 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x6405 h r0 r2 r8 r11 r12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x327941 h r0 r2 r8 r16 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x12312 h b3 b4 b12 b13)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x262548 h r2 r4 r7 r8 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x263472 h r4 r5 r8 r10 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x73920 h b6 b7 b13 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x2644 h r2 r4 r6 r9 r11)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133217 h r0 r5 r6 r11 r17)
  exact f1x198144 h b9 b10 b16 b17
theorem t92 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b13:B 2 5) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t93 h r0 r2 r5 r8 r11 r18 b1 b3 b13
  · exact t94 h r0 r5 r8 r11 r18 b1 b2 b3 b13
theorem t91 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (b1:B 0 2) (b3:B 0 4) (b13:B 2 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270346 h b1 b3 b13 b18)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t92 h r0 r5 r8 r11 r18 b1 b3 b13
  · exact t95 h r0 r8 r11 r18 b1 b3 b5 b13
end A5.App.FFiveStar
