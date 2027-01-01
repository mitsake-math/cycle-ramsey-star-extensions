import A5AppQuadSevenT82
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1042 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b19:B 4 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1043 h r1 r2 r3 r5 r6 r7 r9 r14 r18 b0 b8 b10 b19
  · exact t1044 h r1 r2 r3 r5 r6 r7 r9 r18 b0 b8 b10 b14 b19
theorem t1041 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b19:B 4 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1042 h r1 r2 r3 r5 r6 r7 r9 r18 b0 b8 b10 b19
  · exact t1045 h r1 r2 r3 r5 r6 r7 r9 b0 b8 b10 b18 b19
theorem t1040 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1312000 h b8 b10 b18 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  exact f1x333824 h b11 b12 b16 b18
theorem t1039 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t1038 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1039 h r1 r2 r3 r5 r6 r7 r9 r18 r19 b0 b8 b10
  · exact t1040 h r1 r2 r3 r5 r6 r7 r9 r19 b0 b8 b10 b18
theorem t1037 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1038 h r1 r2 r3 r5 r6 r7 r9 r19 b0 b8 b10
  · exact t1041 h r1 r2 r3 r5 r6 r7 r9 b0 b8 b10 b19
theorem t1036 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x305152 h b11 b13 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x599178 h r1 r3 r7 r10 r13 r16 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t1035 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x536076 h r2 r3 r9 r10 r11 r13 r19)
  exact f1x110592 h b12 b13 b15 b16
theorem t1034 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x823552 h b8 b12 b15 b18 b19)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1035 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r11 r19 b0 b8 b12 b15 b18
  · exact t1036 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r19 b0 b8 b11 b12 b15 b18
theorem t1033 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1585152 h b12 b13 b19 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1032 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1090698 h r1 r3 r7 r10 r13 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x58024 h r3 r5 r7 r9 r13 r14 r15)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1031 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1032 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r13 r15 b0 b8 b12 b18 b19
  · exact t1033 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r15 b0 b8 b12 b13 b18 b19
end A5.App.FQuadSeven
