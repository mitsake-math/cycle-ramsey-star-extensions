import A5AppFiveStarT16
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t306 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x4486 h r1 r2 r7 r8 r12)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t307 h r1 r2 r7 r12 r18 b0 b6 b8
  · exact t312 h r1 r2 r7 r12 b0 b6 b8 b18
theorem t305 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (b0:B 0 1) (b6:B 1 2) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t306 h r1 r2 r7 r12 b0 b6
  · exact t313 h r1 r2 r7 b0 b6 b12
theorem t304 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x66118 h r1 r2 r6 r9 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x8838 h r1 r2 r7 r9 r13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x803392 h r6 r9 r14 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x918144 h r7 r9 r17 r18 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t303 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b10:B 1 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x33094 h r1 r2 r6 r8 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x4486 h r1 r2 r7 r8 r12)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x524642 h r1 r5 r6 r8 r19)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x66118 h r1 r2 r6 r9 r16)
  exact f1x98328 h b3 b4 b15 b16
theorem t302 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b10:B 1 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t303 h r1 r2 r6 r7 r8 r19 b0 b3 b4 b10
  · exact t304 h r1 r2 r6 r7 r19 b0 b3 b4 b8 b10
theorem t301 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x4486 h r1 r2 r7 r8 r12)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x331782 h r1 r2 r12 r16 r18)
  exact f1x196656 h b4 b5 b16 b17
theorem t300 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x4486 h r1 r2 r7 r8 r12)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x331782 h r1 r2 r12 r16 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t299 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x8838 h r1 r2 r7 r9 r13)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303110 h r1 r2 r13 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x794658 h r1 r5 r13 r18 r19)
  exact f1x575488 h b11 b14 b15 b19
theorem t298 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x3234 h r1 r5 r7 r10 r11)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t299 h r1 r2 r5 r6 r7 r10 r13 b0 b3 b4 b11 b14 b17
  · exact t300 h r1 r2 r5 r6 r7 r10 b0 b3 b4 b11 b13 b14 b17
theorem t297 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x132166 h r1 r2 r6 r10 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x17542 h r1 r2 r7 r10 r14)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t298 h r1 r2 r5 r6 r7 r10 b0 b3 b4 b14 b17
  · exact t301 h r1 r2 r6 r7 r10 b0 b3 b4 b5 b14 b17
theorem t296 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t297 h r1 r2 r6 r7 r10 b0 b3 b4
  · exact t302 h r1 r2 r6 r7 b0 b3 b4 b10
theorem t295 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x131298 h r1 r5 r6 r7 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x16612 h r2 r5 r6 r7 r14)
  exact f1x221184 h b13 b14 b16 b17
end A5.App.FFiveStar
