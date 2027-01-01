import A5AppFiveStarT06
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t426 (r2:R 0 3) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x163880 h b3 b5 b15 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x16612 h r2 r5 r6 r7 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x530468 h r2 r5 r11 r12 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x90148 h r2 r5 r13 r14 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t425 (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x4300 h r2 r3 r6 r7 r12)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542732 h r2 r3 r11 r14 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x983040 h b16 b17 b18 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x66316 h r2 r3 r8 r9 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x77836 h r2 r3 r12 r13 r16)
  exact f1x270656 h b6 b8 b13 b18
theorem t424 (r2:R 0 3) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t425 h r2 r3 r7 r9 r11 r12 r14 b0 b1 b15 b17 b18
  · exact t426 h r2 r7 r9 r11 r12 r14 b0 b1 b3 b15 b17 b18
theorem t423 (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t424 h r2 r7 r9 r11 r12 r14 b0 b1 b15 b17 b18
  · exact t427 h r7 r9 r11 r12 r14 b0 b1 b2 b15 b17 b18
theorem t422 (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x45696 h r7 r9 r12 r13 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x54400 h r7 r10 r12 r14 r15)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x53284 h r2 r5 r12 r14 r15)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x4300 h r2 r3 r6 r7 r12)
  exact f1x270346 h b1 b3 b13 b18
theorem t421 (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268928 h r7 r9 r11 r12 r18)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t422 h r7 r9 r11 r12 r14 r15 b0 b1 b17 b18
  · exact t423 h r7 r9 r11 r12 r14 b0 b1 b15 b17 b18
theorem t420 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b17:B 3 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t421 h r7 r9 r11 r12 r14 b0 b1 b17
  · exact t428 h r7 r9 r12 r14 b0 b1 b11 b17
theorem t419 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b8:B 1 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x131760 h r4 r5 r7 r9 r17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x659648 h r6 r7 r12 r17 r19)
  exact f1x270656 h b6 b8 b13 b18
theorem t418 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b8:B 1 4) (b13:B 2 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x268928 h r7 r9 r11 r12 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x284160 h r9 r10 r12 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x918144 h r7 r9 r17 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x479232 h r12 r14 r16 r17 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x131760 h r4 r5 r7 r9 r17)
  exact f1x67602 h b1 b4 b11 b16
theorem t417 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x151936 h r7 r8 r12 r14 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x156288 h r7 r9 r13 r14 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t418 h r7 r9 r12 r14 r17 r18 b0 b1 b8 b13
  · exact t419 h r7 r9 r12 r14 r17 b0 b1 b8 b13 b18
theorem t416 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t417 h r7 r9 r12 r14 r17 b0 b1
  · exact t420 h r7 r9 r12 r14 b0 b1 b17
theorem t415 (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t416 h r7 r9 r12 r14 b0 b1
  · exact t431 h r7 r9 r12 b0 b1 b14
end A5.App.FFiveStar
