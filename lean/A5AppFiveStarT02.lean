import A5AppFiveStarT01
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t486 (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b13:B 2 5) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x263720 h r3 r5 r9 r10 r18)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x811008 h b13 b14 b18 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x17008 h r4 r5 r6 r9 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x51240 h r3 r5 r11 r14 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x84016 h r4 r5 r11 r14 r16)
  exact f1x73920 h b6 b7 b13 b16
theorem t485 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x525848 h r3 r4 r9 r10 r19)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t486 h r3 r4 r5 r9 r10 r11 b0 b1 b7 b13 b19
  · exact t487 h r3 r4 r9 r10 r11 b0 b1 b5 b7 b13 b19
theorem t484 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x9328 h r4 r5 r6 r10 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272396 h r2 r3 r11 r13 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x77836 h r2 r3 r12 r13 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x530468 h r2 r5 r11 r12 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t483 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) (b15:B 3 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x141360 h r4 r5 r11 r13 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x142848 h r9 r10 r11 r13 r17)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x272396 h r2 r3 r11 r13 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x927744 h r11 r13 r17 r18 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t482 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43032 h r3 r4 r11 r13 r15)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t483 h r3 r4 r10 r11 r13 r17 b0 b1 b7 b15
  · exact t484 h r3 r4 r10 r11 r13 b0 b1 b7 b15 b17
theorem t481 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t482 h r3 r4 r10 r11 r13 b0 b1 b7
  · exact t485 h r3 r4 r10 r11 b0 b1 b7 b13
theorem t480 (r3:R 0 4) (r4:R 0 5) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t481 h r3 r4 r10 r11 b0 b1 b7
  · exact t488 h r3 r4 r11 b0 b1 b7 b10
theorem t479 (r3:R 0 4) (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t480 h r3 r4 r11 b0 b1 b7
  · exact t491 h r3 r11 b0 b1 b4 b7
theorem t478 (b0:B 0 1) (b1:B 0 2) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t479 h r3 r11 b0 b1 b7
  · exact t500 h r11 b0 b1 b3 b7
theorem t477 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270346 h b1 b3 b13 b18)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x12312 h b3 b4 b12 b13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x262548 h r2 r4 r7 r8 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x36870 h b1 b2 b12 b15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x297536 h r6 r9 r11 r15 r18)
  exact f1x6156 h b2 b3 b11 b12
theorem t476 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x528418 h b1 b5 b12 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x9328 h r4 r5 r6 r10 r13)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303296 h r6 r7 r13 r15 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272768 h r7 r8 r11 r13 r18)
  exact f1x34826 h b1 b3 b11 b15
theorem t475 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x795712 h r6 r10 r13 r18 r19)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x266258 h b1 b4 b12 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x8404 h r2 r4 r6 r7 r13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x9328 h r4 r5 r6 r10 r13)
  exact f1x20520 h b3 b5 b12 b14
end A5.App.FFiveStar
