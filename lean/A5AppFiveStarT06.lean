import A5AppFiveStarT05
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t438 (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t439 h r5 r7 r12 r13 b0 b1 b9
  · exact t448 h r7 r12 r13 b0 b1 b5 b9
theorem t437 (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x4300 h r2 r3 r6 r7 r12)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x4696 h r3 r4 r6 r9 r12)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x169024 h r6 r10 r12 r15 r17)
  exact f1x557092 h b2 b5 b15 b19
theorem t436 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x5224 h r3 r5 r6 r10 r12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x33960 h r3 r5 r7 r10 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x263720 h r3 r5 r9 r10 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x131496 h r3 r5 r7 r8 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x66316 h r2 r3 r8 r9 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t435 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t436 h r3 r5 r7 r9 r10 r12 b0 b1 b14 b19
  · exact t437 h r3 r7 r9 r10 r12 b0 b1 b5 b14 b19
theorem t434 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x659648 h r6 r7 r12 r17 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x102976 h r6 r9 r12 r15 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331968 h r6 r7 r12 r16 r18)
  exact f1x305152 h b11 b13 b15 b18
theorem t433 (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x525848 h r3 r4 r9 r10 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x34826 h b1 b3 b11 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x624128 h r9 r10 r15 r16 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x33556 h r2 r4 r8 r9 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x132628 h r2 r4 r9 r10 r17)
  exact f1x221184 h b13 b14 b16 b17
theorem t432 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b14:B 2 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x531584 h r7 r10 r11 r12 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x538112 h r9 r10 r12 r13 r19)
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t433 h r4 r7 r9 r10 r12 r19 b0 b1 b11 b13 b14
  · exact t434 h r7 r9 r10 r12 r19 b0 b1 b4 b11 b13 b14
theorem t431 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t432 h r7 r9 r10 r12 r19 b0 b1 b14
  · exact t435 h r7 r9 r10 r12 b0 b1 b14 b19
theorem t430 (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x17008 h r4 r5 r6 r9 r14)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x5224 h r3 r5 r6 r10 r12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x54400 h r7 r10 r12 r14 r15)
  exact f1x34826 h b1 b3 b11 b15
theorem t429 (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x16612 h r2 r5 r6 r7 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x53284 h r2 r5 r12 r14 r15)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x262796 h r2 r3 r7 r9 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x35136 h b6 b8 b11 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x66316 h r2 r3 r8 r9 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x524708 h r2 r5 r7 r8 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t428 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t429 h r2 r5 r7 r9 r12 r14 b0 b1 b11 b17
  · exact t430 h r5 r7 r9 r12 r14 b0 b1 b2 b11 b17
theorem t427 (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x72448 h r8 r9 r11 r12 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x543104 h r7 r8 r11 r14 r19)
  exact f1x983040 h b16 b17 b18 b19
end A5.App.FFiveStar
