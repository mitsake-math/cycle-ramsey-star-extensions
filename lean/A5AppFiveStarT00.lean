import A5AppFiveStarC05
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t510 (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x927744 h r11 r13 r17 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x450560 h r13 r14 r15 r17 r18)
  exact f1x540682 h b1 b3 b14 b19
theorem t509 (r5:R 0 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x330048 h r6 r8 r11 r16 r18)
  exact f1x792 h b3 b4 b8 b9
theorem t508 (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) (b9:B 1 5) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x198 h b1 b2 b6 b7)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x9328 h r4 r5 r6 r10 r13)
  exact f1x132101 h b0 b2 b10 b17
theorem t507 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b9:B 1 5) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x268308 h r2 r4 r11 r12 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x3172 h r2 r5 r6 r10 r11)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x330048 h r6 r8 r11 r16 r18)
  exact f1x198144 h b9 b10 b16 b17
theorem t506 (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x141360 h r4 r5 r11 r13 r17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t507 h r2 r4 r5 r11 r13 r15 r18 b0 b1 b3 b7 b9 b17
  · exact t508 h r4 r5 r11 r13 r15 r18 b0 b1 b2 b3 b7 b9 b17
theorem t505 (r5:R 0 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t506 h r4 r5 r11 r13 r15 r18 b0 b1 b3 b7 b9
  · exact t509 h r5 r11 r13 r15 r18 b0 b1 b3 b4 b7 b9
theorem t504 (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t505 h r5 r11 r13 r15 r18 b0 b1 b3 b7 b9
  · exact t510 h r11 r13 r15 r18 b0 b1 b3 b5 b7 b9
theorem t503 (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x33556 h r2 r4 r8 r9 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x72448 h r8 r9 r11 r12 r16)
  exact f1x65681 h b0 b4 b7 b16
theorem t502 (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297536 h r6 r9 r11 r15 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x43776 h r8 r9 r11 r13 r15)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102976 h r6 r9 r12 r15 r16)
  exact f1x328064 h b7 b8 b16 b18
theorem t501 (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t502 h r6 r9 r11 r15 b0 b1 b3 b7
  · exact t503 h r9 r11 r15 b0 b1 b3 b6 b7
theorem t500 (r11:R 2 3) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x32905 h b0 b3 b7 b15)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t501 h r9 r11 r15 b0 b1 b3 b7
  · exact t504 h r11 r15 b0 b1 b3 b7 b9
theorem t499 (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x198 h b1 b2 b6 b7)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x213568 h r6 r9 r14 r16 r17)
  exact f1x132101 h b0 b2 b10 b17
end A5.App.FFiveStar
