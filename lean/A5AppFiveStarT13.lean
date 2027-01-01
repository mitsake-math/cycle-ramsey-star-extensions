import A5AppFiveStarT12
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t354 (r1:R 0 2) (r4:R 0 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b14:B 2 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t355 h r1 r4 r11 r15 r17 b0 b7 b14
  · exact t362 h r1 r4 r15 r17 b0 b7 b11 b14
theorem t353 (r1:R 0 2) (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b7:B 1 3) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x17938 h r1 r4 r9 r10 r14)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x573446 h r1 r2 r14 r15 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t352 (r1:R 0 2) (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b7:B 1 3) (b16:B 3 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x296978 h r1 r4 r11 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x802834 h r1 r4 r14 r18 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x426032 h r4 r5 r15 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x450560 h r13 r14 r15 r17 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x262482 h r1 r4 r6 r8 r18)
  exact f1x73920 h b6 b7 b13 b16
theorem t351 (r1:R 0 2) (r4:R 0 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x180234 h r1 r3 r14 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x213010 h r1 r4 r14 r16 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t352 h r1 r4 r14 r15 r17 r18 b0 b3 b7 b16
  · exact t353 h r1 r4 r14 r15 r17 b0 b3 b7 b16 b18
theorem t350 (r1:R 0 2) (r4:R 0 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t351 h r1 r4 r14 r15 r17 b0 b7
  · exact t354 h r1 r4 r15 r17 b0 b7 b14
theorem t349 (r1:R 0 2) (r4:R 0 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t350 h r1 r4 r15 r17 b0 b7
  · exact t365 h r1 r4 r15 b0 b7 b17
theorem t348 (r1:R 0 2) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t349 h r1 r4 r15 b0 b7
  · exact t372 h r1 r15 b0 b4 b7
theorem t347 (r1:R 0 2) (b0:B 0 1) (b7:B 1 3) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t348 h r1 r15 b0 b7
  · exact t389 h r1 b0 b7 b15
theorem t346 (r1:R 0 2) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x927744 h r11 r13 r17 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x450560 h r13 r14 r15 r17 r18)
  exact f1x540992 h b6 b8 b14 b19
theorem t345 (r1:R 0 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x3234 h r1 r5 r7 r10 r11)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x54400 h r7 r10 r12 r14 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x91264 h r7 r10 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x450560 h r13 r14 r15 r17 r18)
  exact f1x196656 h b4 b5 b16 b17
theorem t344 (r1:R 0 2) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t345 h r1 r7 r10 r11 r13 r15 r18 b0 b2 b4 b6 b8
  · exact t346 h r1 r7 r11 r13 r15 r18 b0 b2 b4 b6 b8 b10
theorem t343 (r1:R 0 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x2442 h r1 r3 r7 r8 r11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272768 h r7 r8 r11 r13 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x78208 h r7 r8 r12 r13 r16)
  exact f1x327692 h b2 b3 b16 b18
end A5.App.FFiveStar
