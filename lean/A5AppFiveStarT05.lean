import A5AppFiveStarT04
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t450 (r2:R 0 3) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272768 h r7 r8 r11 r13 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x4300 h r2 r3 r6 r7 r12)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45076 h r2 r4 r12 r13 r15)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542732 h r2 r3 r11 r14 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x151564 h r2 r3 r12 r14 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t449 (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b9:B 1 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x78208 h r7 r8 r12 r13 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t450 h r2 r7 r8 r11 r12 r13 b0 b1 b5 b9 b16
  · exact t451 h r2 r7 r8 r12 r13 b0 b1 b5 b9 b11 b16
theorem t448 (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b9:B 1 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t449 h r7 r8 r12 r13 b0 b1 b5 b9
  · exact t452 h r7 r12 r13 b0 b1 b5 b8 b9
theorem t447 (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x16612 h r2 r5 r6 r7 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303296 h r6 r7 r13 r15 r18)
  exact f1x98328 h b3 b4 b15 b16
theorem t446 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x8404 h r2 r4 r6 r7 r13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x262548 h r2 r4 r7 r8 r18)
  exact f1x330 h b1 b3 b6 b8
theorem t445 (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t446 h r2 r4 r5 r7 r12 r13 r18 b0 b1 b3 b9 b16
  · exact t447 h r2 r5 r7 r12 r13 r18 b0 b1 b3 b4 b9 b16
theorem t444 (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b9:B 1 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x331968 h r6 r7 r12 r16 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x78208 h r7 r8 r12 r13 r16)
  exact f1x330 h b1 b3 b6 b8
theorem t443 (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b9:B 1 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t444 h r5 r7 r12 r13 r16 r18 b0 b1 b3 b9
  · exact t445 h r5 r7 r12 r13 r18 b0 b1 b3 b9 b16
theorem t442 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b9:B 1 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x78208 h r7 r8 r12 r13 r16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x33960 h r3 r5 r7 r10 r15)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x51240 h r3 r5 r11 r14 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x286760 h r3 r5 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x647168 h r13 r14 r15 r16 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t441 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x4300 h r2 r3 r6 r7 r12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x77836 h r2 r3 r12 r13 r16)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45076 h r2 r4 r12 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x536624 h r4 r5 r12 r13 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268308 h r2 r4 r11 r12 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x137256 h r3 r5 r11 r12 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t440 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t441 h r2 r3 r5 r7 r12 r13 b0 b1 b9
  · exact t442 h r3 r5 r7 r12 r13 b0 b1 b2 b9
theorem t439 (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t440 h r3 r5 r7 r12 r13 b0 b1 b9
  · exact t443 h r5 r7 r12 r13 b0 b1 b3 b9
end A5.App.FFiveStar
