import A5AppFiveStarT32
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t114 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r18:R 4 5) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x266321 h r0 r4 r6 r12 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x268308 h r2 r4 r11 r12 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x330 h b1 b3 b6 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x266755 h r0 r1 r9 r12 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x296978 h r1 r4 r11 r15 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x396 h b2 b3 b7 b8)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x10385 h r0 r4 r7 r11 r13)
  exact f1x26112 h b9 b10 b13 b14
theorem t113 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x37056 h b6 b7 b12 b15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x2644 h r2 r4 r6 r9 r11)
  exact f1x99072 h b8 b9 b15 b16
theorem t112 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x295429 h r0 r2 r9 r15 r18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x296978 h r1 r4 r11 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x426032 h r4 r5 r15 r17 r18)
  exact f1x198144 h b9 b10 b16 b17
theorem t111 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x18593 h r0 r5 r7 r11 r14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x84016 h r4 r5 r11 r14 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x282672 h r4 r5 r12 r14 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t112 h r0 r2 r4 r5 r11 r14 r15 r18 b3 b7 b8 b10 b12 b16
  · exact t113 h r0 r2 r4 r5 r11 r14 r18 b3 b7 b8 b10 b12 b15 b16
theorem t110 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r18:R 4 5) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t111 h r0 r4 r5 r11 r14 r18 b3 b8 b10
  · exact t114 h r0 r4 r5 r11 r18 b3 b8 b10 b14
theorem t109 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t110 h r0 r4 r5 r11 r18 b3 b8 b10
  · exact t115 h r0 r4 r5 r11 b3 b8 b10 b18
theorem t108 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134147 h r0 r1 r10 r11 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x270656 h b6 b8 b13 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67665 h r0 r4 r6 r11 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x2644 h r2 r4 r6 r9 r11)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x19461 h r0 r2 r10 r11 r14)
  exact f1x221184 h b13 b14 b16 b17
theorem t107 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67665 h r0 r4 r6 r11 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x266321 h r0 r4 r6 r12 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x2644 h r2 r4 r6 r9 r11)
  exact f1x13056 h b8 b9 b12 b13
theorem t106 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134147 h r0 r1 r10 r11 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x296978 h r1 r4 r11 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x19461 h r0 r2 r10 r11 r14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x268308 h r2 r4 r11 r12 r18)
  exact f1x184320 h b12 b14 b15 b17
theorem t105 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787473 h r0 r4 r10 r18 r19)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t106 h r0 r1 r4 r10 r11 r18 b3 b8 b13 b19
  · exact t107 h r0 r4 r10 r11 r18 b1 b3 b8 b13 b19
theorem t104 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t105 h r0 r4 r10 r11 r18 b3 b8 b13
  · exact t108 h r0 r4 r10 r11 b3 b8 b13 b18
theorem t103 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b14:B 2 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x330 h b1 b3 b6 b8)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134147 h r0 r1 r10 r11 r17)
  exact f1x147648 h b6 b7 b14 b17
end A5.App.FFiveStar
