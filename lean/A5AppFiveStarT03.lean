import A5AppFiveStarT02
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t474 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x573632 h r6 r7 r14 r15 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x543104 h r7 r8 r11 r14 r19)
  exact f1x34826 h b1 b3 b11 b15
theorem t473 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t474 h r6 r7 r8 r13 r14 r19 b0 b1 b3 b12
  · exact t475 h r6 r7 r8 r13 r19 b0 b1 b3 b12 b14
theorem t472 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t473 h r6 r7 r8 r13 r19 b0 b1 b3 b12
  · exact t476 h r6 r7 r8 r13 b0 b1 b3 b12 b19
theorem t471 (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t472 h r6 r7 r8 r13 b0 b1 b3 b12
  · exact t477 h r6 r7 r8 b0 b1 b3 b12 b13
theorem t470 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x36870 h b1 b2 b12 b15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x33960 h r3 r5 r7 r10 r15)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x303296 h r6 r7 r13 r15 r18)
  exact f1x24624 h b4 b5 b13 b14
theorem t469 (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x262796 h r2 r3 r7 r9 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x525452 h r2 r3 r7 r10 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x132364 h r2 r3 r8 r10 r17)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272396 h r2 r3 r11 r13 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t468 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t469 h r2 r3 r7 r8 r10 r18 b0 b1 b4 b12 b14
  · exact t470 h r3 r7 r8 r10 r18 b0 b1 b2 b4 b12 b14
theorem t467 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x460032 h r8 r10 r16 r17 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x180544 h r6 r8 r14 r15 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x213568 h r6 r9 r14 r16 r17)
  exact f1x1584 h b4 b5 b9 b10
theorem t466 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x16744 h r3 r5 r6 r8 r14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x131496 h r3 r5 r7 r8 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x286760 h r3 r5 r13 r14 r18)
  exact f1x8273 h b0 b4 b6 b13
theorem t465 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t466 h r3 r5 r7 r8 r14 r16 r18 b0 b1 b4 b11 b12
  · exact t467 h r3 r7 r8 r14 r16 r18 b0 b1 b4 b5 b11 b12
theorem t464 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b12:B 2 4) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x272768 h r7 r8 r11 r13 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x543104 h r7 r8 r11 r14 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x2380 h r2 r3 r6 r8 r11)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x16744 h r3 r5 r6 r8 r14)
  exact f1x528418 h b1 b5 b12 b19
theorem t463 (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b12:B 2 4) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t464 h r3 r7 r8 r11 r14 r18 b0 b1 b4 b12
  · exact t465 h r3 r7 r8 r14 r18 b0 b1 b4 b11 b12
end A5.App.FFiveStar
