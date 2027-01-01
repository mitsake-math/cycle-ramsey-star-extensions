import A5AppQuadStarT60
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t458 (r4:R 0 5) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b16:B 3 5) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x442386 h r1 r4 r14 r15 r17 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x188440 h r3 r4 r13 r14 r15 r17)
  exact f1x330 h b1 b3 b6 b8
theorem t457 (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b16:B 3 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x73920 h b6 b7 b13 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t458 h r4 r13 r14 r15 r17 r18 b6 b7 b8 b10 b16
  · exact t459 h r4 r13 r14 r15 r18 b6 b7 b8 b10 b16 b17
theorem t456 (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x638994 h r1 r4 r14 r15 r16 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x524577 h b0 b5 b8 b19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x529472 h b6 b10 b12 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x102915 h r0 r1 r9 r12 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x217112 h r3 r4 r12 r14 r16 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t455 (r4:R 0 5) (r5:R 0 6) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x118832 h r4 r5 r12 r14 r15 r16)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x313392 h r4 r5 r11 r14 r15 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x84513 h r0 r5 r9 r11 r14 r16)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x122920 h r3 r5 r13 r14 r15 r16)
  exact f1x270656 h b6 b8 b13 b18
theorem t454 (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t455 h r4 r5 r14 r15 r16 b6 b7 b8 b10
  · exact t456 h r4 r14 r15 r16 b5 b6 b7 b8 b10
theorem t453 (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t454 h r4 r14 r15 r16 b6 b7 b8 b10
  · exact t457 h r4 r14 r15 b6 b7 b8 b10 b16
theorem t452 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x638994 h r1 r4 r14 r15 r16 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t451 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x37460 h r2 r4 r6 r9 r12 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x82532 h r2 r5 r6 r9 r14 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x541272 h r3 r4 r6 r9 r14 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x4355 h b0 b1 b8 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295494 h r1 r2 r6 r9 r15 r18)
  exact f1x328064 h b7 b8 b16 b18
theorem t450 (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x655744 h b7 b8 b17 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x581652 h r2 r4 r13 r14 r15 r19)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t451 h r2 r4 r5 r6 r9 r14 r15 r19 b0 b7 b8 b10 b13 b17
  · exact t452 h r2 r4 r5 r6 r14 r15 r19 b0 b7 b8 b9 b10 b13 b17
theorem t449 (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x148052 h r2 r4 r6 r9 r14 r17)
  exact f1x262665 h b0 b3 b9 b18
theorem t448 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x217112 h r3 r4 r12 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x188440 h r3 r4 r13 r14 r15 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x4355 h b0 b1 b8 b12)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x98890 h r1 r3 r6 r9 r15 r16)
  exact f1x13056 h b8 b9 b12 b13
theorem t447 (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x328064 h b7 b8 b16 b18)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t448 h r3 r4 r6 r14 r15 r16 r17 b0 b7 b8 b10 b18
  · exact t449 h r4 r6 r14 r15 r16 r17 b0 b3 b7 b8 b10 b18
end A5.App.FQuadStar
