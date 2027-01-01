import A5AppQuadStarT20
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t938 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x147648 h b6 b7 b14 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x77961 h r0 r3 r7 r12 r13 r16)
  exact f1x266816 h b6 b9 b12 b18
theorem t937 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x74060 h r2 r3 r6 r8 r13 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x527436 h r2 r3 r6 r10 r11 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x295552 h b7 b9 b15 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x77961 h r0 r3 r7 r12 r13 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t936 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t937 h r0 r1 r2 r3 r6 r10 r13 r16 r19 b4 b5 b9 b14 b17 b18
  · exact t938 h r0 r1 r2 r3 r10 r13 r16 r19 b4 b5 b6 b9 b14 b17 b18
theorem t935 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x147648 h b6 b7 b14 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303235 h r0 r1 r7 r13 r15 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t934 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331845 h r0 r2 r6 r12 r16 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t933 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x795651 h r0 r1 r10 r13 r18 r19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t934 h r0 r1 r2 r3 r6 r10 r13 r16 r18 b4 b5 b9 b14 b17 b19
  · exact t935 h r0 r1 r2 r3 r10 r13 r16 r18 b4 b5 b6 b9 b14 b17 b19
theorem t932 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x91141 h r0 r2 r10 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x205827 h r0 r1 r10 r13 r16 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t933 h r0 r1 r2 r3 r10 r13 r16 r18 b4 b5 b9 b14 b17
  · exact t936 h r0 r1 r2 r3 r10 r13 r16 b4 b5 b9 b14 b17 b18
theorem t931 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t932 h r0 r1 r2 r3 r10 r13 r16 b4 b5 b9
  · exact t939 h r0 r1 r2 r3 r10 r13 b4 b5 b9 b16
theorem t930 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t931 h r0 r1 r2 r3 r10 r13 b4 b5 b9
  · exact t946 h r0 r1 r2 r3 r10 b4 b5 b9 b13
theorem t929 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x184320 h b12 b14 b15 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x106755 h r0 r1 r8 r13 r15 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x41610 h r1 r3 r7 r9 r13 r15)
  exact f1x6528 h b7 b8 b11 b12
theorem t928 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x78085 h r0 r2 r8 r12 r13 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x70220 h r2 r3 r6 r9 r12 r16)
  exact f1x35136 h b6 b8 b11 b15
theorem t927 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r13:R 2 5) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x196656 h b4 b5 b16 b17)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t928 h r0 r1 r2 r3 r9 r12 r13 r16 b4 b5 b14 b17
  · exact t929 h r0 r1 r2 r3 r9 r13 r16 b4 b5 b12 b14 b17
end A5.App.FQuadStar
