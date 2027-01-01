import A5AppQuadStarT08
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1082 (r0:R 0 1) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x631872 h r6 r10 r13 r15 r16 r19)
  exact f1x1584 h b4 b5 b9 b10
theorem t1081 (r0:R 0 1) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x568832 h r9 r10 r11 r13 r15 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x725568 h r6 r9 r12 r16 r17 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x639552 h r6 r9 r14 r15 r16 r19)
  exact f1x147462 h b1 b2 b14 b17
theorem t1080 (r0:R 0 1) (r11:R 2 3) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x327692 h b2 b3 b16 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1081 h r0 r9 r11 r12 r13 r15 r16 r19 b1 b2 b3 b4 b5 b18
  · exact t1082 h r0 r11 r12 r13 r15 r16 r19 b1 b2 b3 b4 b5 b9 b18
theorem t1079 (r0:R 0 1) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x920128 h r6 r9 r11 r17 r18 r19)
  exact f1x540682 h b1 b3 b14 b19
theorem t1078 (r0:R 0 1) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x805504 h r7 r9 r11 r14 r18 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x414336 h r7 r9 r12 r14 r17 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t1077 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t1078 h r0 r6 r7 r8 r9 r11 r14 r18 b1 b2 b3 b4 b5 b10
  · exact t1079 h r0 r6 r7 r8 r9 r11 r18 b1 b2 b3 b4 b5 b10 b14
theorem t1076 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540682 h b1 b3 b14 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x400896 h r9 r10 r11 r12 r17 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x855104 h r6 r10 r11 r16 r18 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x925888 h r6 r7 r13 r17 r18 r19)
  exact f1x73734 h b1 b2 b13 b16
theorem t1075 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x320640 h r7 r10 r13 r14 r15 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x314880 h r9 r10 r11 r14 r15 r18)
  exact f1x660 h b2 b4 b7 b9
theorem t1074 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x347392 h r8 r10 r11 r14 r16 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x855104 h r6 r10 r11 r16 r18 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x396 h b2 b3 b7 b8)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x349312 h r7 r10 r12 r14 r16 r18)
  exact f1x528418 h b1 b5 b12 b19
theorem t1073 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1074 h r0 r10 r11 r14 r16 r18 b1 b2 b3 b4 b5
  · exact t1075 h r0 r10 r11 r14 r18 b1 b2 b3 b4 b5 b16
theorem t1072 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t1073 h r0 r10 r11 r14 r18 b1 b2 b3 b4 b5
  · exact t1076 h r0 r10 r11 r18 b1 b2 b3 b4 b5 b14
theorem t1071 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t1072 h r0 r10 r11 r18 b1 b2 b3 b4 b5
  · exact t1077 h r0 r11 r18 b1 b2 b3 b4 b5 b10
end A5.App.FQuadStar
