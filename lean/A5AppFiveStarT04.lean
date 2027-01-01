import A5AppFiveStarT03
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t462 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b12:B 2 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t463 h r3 r7 r8 r14 r18 b0 b1 b4 b12
  · exact t468 h r3 r7 r8 r18 b0 b1 b4 b12 b14
theorem t461 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x33432 h r3 r4 r7 r9 r15)
  exact f1x36870 h b1 b2 b12 b15
theorem t460 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x528418 h b1 b5 b12 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x131496 h r3 r5 r7 r8 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t459 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x524708 h r2 r5 r7 r8 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x525452 h r2 r3 r7 r10 r19)
  exact f1x1122 h b1 b5 b6 b10
theorem t458 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x262548 h r2 r4 r7 r8 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x333824 h b11 b12 b16 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x2380 h r2 r3 r6 r8 r11)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x33556 h r2 r4 r8 r9 r15)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x110592 h b12 b13 b15 b16)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t459 h r2 r3 r4 r7 r8 r9 r11 r13 r19 b0 b1 b6 b12 b15 b16 b18
  · exact t460 h r2 r3 r4 r7 r8 r9 r11 r13 b0 b1 b6 b12 b15 b16 b18 b19
theorem t457 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x65944 h r3 r4 r7 r8 r16)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t458 h r2 r3 r4 r7 r8 b0 b1 b12 b16
  · exact t461 h r3 r4 r7 r8 b0 b1 b2 b12 b16
theorem t456 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t457 h r3 r4 r7 r8 b0 b1 b12
  · exact t462 h r3 r7 r8 b0 b1 b4 b12
theorem t455 (r7:R 1 3) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t456 h r3 r7 r8 b0 b1 b12
  · exact t471 h r7 r8 b0 b1 b3 b12
theorem t454 (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x548888 h r3 r4 r13 r14 r19)
  exact f1x16481 h b0 b5 b6 b14
theorem t453 (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x659648 h r6 r7 r12 r17 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x531584 h r7 r10 r11 r12 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x573632 h r6 r7 r14 r15 r19)
  exact f1x165120 h b8 b10 b15 b17
theorem t452 (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t453 h r6 r7 r12 r13 r19 b0 b1 b5 b8 b9
  · exact t454 h r7 r12 r13 r19 b0 b1 b5 b6 b8 b9
theorem t451 (r2:R 0 3) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x67602 h b1 b4 b11 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x8404 h r2 r4 r6 r7 r13)
  exact f1x68160 h b6 b9 b11 b16
end A5.App.FFiveStar
