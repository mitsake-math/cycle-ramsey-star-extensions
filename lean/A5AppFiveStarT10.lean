import A5AppFiveStarT09
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t390 (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t391 h r1 r3 r8 r9 b0 b7 b15
  · exact t396 h r1 r3 r8 b0 b7 b9 b15
theorem t389 (r1:R 0 2) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t390 h r1 r3 r8 b0 b7 b15
  · exact t405 h r1 r3 b0 b7 b8 b15
theorem t388 (r1:R 0 2) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x396 h b2 b3 b7 b8)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x721664 h r8 r9 r16 r17 r19)
  exact f1x132101 h b0 b2 b10 b17
theorem t387 (r1:R 0 2) (r2:R 0 3) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x573446 h r1 r2 r14 r15 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x559138 h r1 r5 r11 r15 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x33094 h r1 r2 r6 r8 r15)
  exact f1x1320 h b3 b5 b8 b10
theorem t386 (r1:R 0 2) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t387 h r1 r2 r15 r16 r19 b0 b3 b4 b7 b10
  · exact t388 h r1 r15 r16 r19 b0 b2 b3 b4 b7 b10
theorem t385 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x33094 h r1 r2 r6 r8 r15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x66118 h r1 r2 r6 r9 r16)
  exact f1x10880 h b7 b9 b11 b13
theorem t384 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x329738 h r1 r3 r11 r16 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x33094 h r1 r2 r6 r8 r15)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x102976 h r6 r9 r12 r15 r16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657418 h r1 r3 r11 r17 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x180234 h r1 r3 r14 r15 r17)
  exact f1x811008 h b13 b14 b18 b19
theorem t383 (r1:R 0 2) (r3:R 0 4) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x106506 h r1 r3 r13 r15 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t384 h r1 r3 r6 r11 r15 r16 b0 b4 b7 b10 b13
  · exact t385 h r1 r3 r6 r15 r16 b0 b4 b7 b10 b11 b13
theorem t382 (r1:R 0 2) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t383 h r1 r3 r15 r16 b0 b4 b7 b10
  · exact t386 h r1 r15 r16 b0 b3 b4 b7 b10
theorem t381 (r1:R 0 2) (r6:R 1 2) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x132166 h r1 r2 r6 r10 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331782 h r1 r2 r12 r16 r18)
  exact f1x13056 h b8 b9 b12 b13
theorem t380 (r1:R 0 2) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x66118 h r1 r2 r6 r9 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x262730 h r1 r3 r6 r9 r18)
  exact f1x396 h b2 b3 b7 b8
theorem t379 (r1:R 0 2) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t380 h r1 r6 r9 r10 r15 r16 r18 b0 b4 b7 b8 b13
  · exact t381 h r1 r6 r10 r15 r16 r18 b0 b4 b7 b8 b9 b13
end A5.App.FFiveStar
