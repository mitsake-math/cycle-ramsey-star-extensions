import A5AppQuadStarT09
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1070 (r0:R 0 1) (r11:R 2 3) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t1071 h r0 r11 r18 b1 b2 b3 b4 b5
  · exact t1080 h r0 r11 b1 b2 b3 b4 b5 b18
theorem t1069 (r0:R 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t1070 h r0 r11 b1 b2 b3 b4 b5
  · exact t1083 h r0 b1 b2 b3 b4 b5 b11
theorem t1068 (r0:R 0 1) (r3:R 0 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x549385 h r0 r3 r9 r13 r14 r19)
  exact f1x528418 h b1 b5 b12 b19
theorem t1067 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x549385 h r0 r3 r9 r13 r14 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t1066 (r0:R 0 1) (r3:R 0 4) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1067 h r0 r3 r6 r13 r14 r16 r17 b1 b2 b4 b5 b11
  · exact t1068 h r0 r3 r13 r14 r16 r17 b1 b2 b4 b5 b6 b11
theorem t1065 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x138249 h r0 r3 r10 r11 r12 r17)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x147462 h b1 b2 b14 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542857 h r0 r3 r7 r11 r14 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t1064 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x272521 h r0 r3 r7 r11 r13 r18)
  exact f1x73734 h b1 b2 b13 b16
theorem t1063 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t1064 h r0 r3 r6 r7 r10 r11 r18 b1 b2 b4 b5 b9
  · exact t1065 h r0 r3 r6 r7 r10 r11 b1 b2 b4 b5 b9 b18
theorem t1062 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43529 h r0 r3 r9 r11 r13 r15)
  exact f1x557092 h b2 b5 b15 b19
theorem t1061 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x721417 h r0 r3 r9 r16 r17 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x36870 h b1 b2 b12 b15)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x147462 h b1 b2 b14 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x52233 h r0 r3 r10 r11 r14 r15)
  exact f1x1188 h b2 b5 b7 b10
theorem t1060 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x549385 h r0 r3 r9 r13 r14 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x138249 h r0 r3 r10 r11 r12 r17)
  exact f1x1122 h b1 b5 b6 b10
theorem t1059 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1060 h r0 r3 r9 r11 r13 r19 b1 b2 b4 b5
  · exact t1061 h r0 r3 r9 r11 r19 b1 b2 b4 b5 b13
end A5.App.FQuadStar
