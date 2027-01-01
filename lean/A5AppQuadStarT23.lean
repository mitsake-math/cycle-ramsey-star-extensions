import A5AppQuadStarT22
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t914 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x659525 h r0 r2 r6 r12 r17 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t913 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x803331 h r0 r1 r9 r14 r18 r19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t914 h r0 r1 r2 r3 r6 r9 r14 r17 r19 b4 b5 b13 b16 b18
  · exact t915 h r0 r1 r2 r3 r9 r14 r17 r19 b4 b5 b6 b13 b16 b18
theorem t912 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x156165 h r0 r2 r9 r13 r14 r17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t913 h r0 r1 r2 r3 r9 r14 r17 r19 b4 b5 b13 b16
  · exact t916 h r0 r1 r2 r3 r9 r14 r17 b4 b5 b13 b16 b19
theorem t911 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x68362 h r1 r3 r8 r9 r11 r16)
  exact f1x270656 h b6 b8 b13 b18
theorem t910 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x98890 h r1 r3 r6 r9 r15 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x70220 h r2 r3 r6 r9 r12 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x540876 h r2 r3 r6 r7 r14 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x165120 h b8 b10 b15 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x68362 h r1 r3 r8 r9 r11 r16)
  exact f1x305152 h b11 b13 b15 b18
theorem t909 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x549385 h r0 r3 r9 r13 r14 r19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t910 h r0 r1 r2 r3 r6 r9 r14 r16 r19 b4 b5 b10 b13 b17 b18
  · exact t911 h r0 r1 r2 r3 r9 r14 r16 r19 b4 b5 b6 b10 b13 b17 b18
theorem t908 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x72201 h r0 r3 r9 r11 r12 r16)
  exact f1x529472 h b6 b10 b12 b19
theorem t907 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331845 h r0 r2 r6 r12 r16 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t906 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x803331 h r0 r1 r9 r14 r18 r19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t907 h r0 r1 r2 r3 r6 r9 r14 r16 r18 b4 b5 b10 b17 b19
  · exact t908 h r0 r1 r2 r3 r9 r14 r16 r18 b4 b5 b6 b10 b17 b19
theorem t905 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x213507 h r0 r1 r9 r14 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x83462 h r1 r2 r9 r10 r14 r16)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t906 h r0 r1 r2 r3 r9 r14 r16 r18 b4 b5 b10 b17
  · exact t909 h r0 r1 r2 r3 r9 r14 r16 b4 b5 b10 b17 b18
theorem t904 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t905 h r0 r1 r2 r3 r9 r14 r16 b4 b5
  · exact t912 h r0 r1 r2 r3 r9 r14 b4 b5 b16
theorem t903 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t904 h r0 r1 r2 r3 r9 r14 b4 b5
  · exact t919 h r0 r1 r2 r3 r9 b4 b5 b14
end A5.App.FQuadStar
