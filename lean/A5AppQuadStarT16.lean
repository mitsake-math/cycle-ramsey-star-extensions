import A5AppQuadStarT15
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t998 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x180297 h r0 r3 r6 r14 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573571 h r0 r1 r7 r14 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x50314 h r1 r3 r7 r10 r14 r15)
  exact f1x529472 h b6 b10 b12 b19
theorem t997 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x151689 h r0 r3 r7 r12 r14 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x147850 h r1 r3 r7 r8 r14 r17)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t998 h r0 r1 r3 r7 r14 r15 r17 b2 b4 b5 b8 b12 b16
  · exact t999 h r0 r1 r3 r7 r14 r17 b2 b4 b5 b8 b12 b15 b16
theorem t996 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t997 h r0 r1 r3 r7 r14 r17 b2 b4 b5 b16
  · exact t1000 h r0 r1 r3 r7 r17 b2 b4 b5 b14 b16
theorem t995 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t996 h r0 r1 r3 r7 r17 b2 b4 b5 b16
  · exact t1001 h r0 r1 r3 r17 b2 b4 b5 b7 b16
theorem t994 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264842 h r1 r3 r7 r9 r11 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x68362 h r1 r3 r8 r9 r11 r16)
  exact f1x21760 h b8 b10 b12 b14
theorem t993 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264842 h r1 r3 r7 r9 r11 r18)
  exact f1x134208 h b6 b10 b11 b17
theorem t992 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x102915 h r0 r1 r9 r12 r15 r16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x98890 h r1 r3 r6 r9 r15 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x41610 h r1 r3 r7 r9 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573571 h r0 r1 r7 r14 r15 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t991 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x213507 h r0 r1 r9 r14 r16 r17)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t992 h r0 r1 r3 r7 r9 r14 r15 r16 b2 b4 b5 b10 b17
  · exact t993 h r0 r1 r3 r7 r9 r14 r16 b2 b4 b5 b10 b15 b17
theorem t990 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t991 h r0 r1 r3 r7 r9 r14 r16 b2 b4 b5 b10
  · exact t994 h r0 r1 r3 r7 r9 r16 b2 b4 b5 b10 b14
theorem t989 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x52233 h r0 r3 r10 r11 r14 r15)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x280074 h r1 r3 r9 r10 r14 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x459785 h r0 r3 r10 r16 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331907 h r0 r1 r7 r12 r16 r18)
  exact f1x13056 h b8 b9 b12 b13
theorem t988 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x287753 h r0 r3 r10 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x795651 h r0 r1 r10 r13 r18 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t987 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b17:B 3 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x102915 h r0 r1 r9 r12 r15 r16)
  exact f1x6528 h b7 b8 b11 b12
end A5.App.FQuadStar
