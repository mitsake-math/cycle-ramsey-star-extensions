import A5AppQuadSevenT84
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1018 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x396810 h r1 r3 r9 r10 r11 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x282124 h r2 r3 r9 r10 r11 r14 r18)
  exact f1x184320 h b12 b14 b15 b17
theorem t1017 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1018 h r1 r2 r3 r5 r6 r7 r9 r10 r11 r18 b0 b8 b12 b15 b19
  · exact t1019 h r1 r2 r3 r5 r6 r7 r9 r10 r18 b0 b8 b11 b12 b15 b19
theorem t1016 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  exact f1x110592 h b12 b13 b15 b16
theorem t1015 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1016 h r1 r2 r3 r5 r6 r7 r9 r10 r18 r19 b0 b8 b12 b15
  · exact t1017 h r1 r2 r3 r5 r6 r7 r9 r10 r18 b0 b8 b12 b15 b19
theorem t1014 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1013 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1014 h r1 r2 r3 r5 r6 r7 r9 r10 r15 r18 b0 b8 b12
  · exact t1015 h r1 r2 r3 r5 r6 r7 r9 r10 r18 b0 b8 b12 b15
theorem t1012 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1011 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1012 h r1 r2 r3 r5 r6 r7 r9 r10 r12 r18 b0 b8
  · exact t1013 h r1 r2 r3 r5 r6 r7 r9 r10 r18 b0 b8 b12
theorem t1010 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b8:B 1 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1011 h r1 r2 r3 r5 r6 r7 r9 r10 r18 b0 b8
  · exact t1020 h r1 r2 r3 r5 r6 r7 r9 r10 b0 b8 b18
theorem t1009 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b8:B 1 4) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1010 h r1 r2 r3 r5 r6 r7 r9 r10 b0 b8
  · exact t1037 h r1 r2 r3 r5 r6 r7 r9 b0 b8 b10
theorem t1008 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1132544 h b11 b14 b16 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x312838 h r1 r2 r9 r10 r14 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1007 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  exact f1x1671168 h b15 b16 b19 b20
end A5.App.FQuadSeven
