import A5AppQuadSevenT72
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1162 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1163 h r1 r2 r3 r4 r7 r8 r9 r10 r14 r15 b0 b5 b17 b19 b20
  · exact t1164 h r1 r2 r3 r4 r7 r8 r9 r10 r14 b0 b5 b15 b17 b19 b20
theorem t1161 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1098378 h r1 r3 r7 r9 r14 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1160 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1161 h r1 r2 r3 r4 r7 r8 r9 r10 r14 r20 b0 b5 b17 b19
  · exact t1162 h r1 r2 r3 r4 r7 r8 r9 r10 r14 b0 b5 b17 b19 b20
theorem t1159 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x152340 h r2 r4 r8 r9 r12 r14 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x156428 h r2 r3 r8 r9 r13 r14 r17)
  exact f1x110592 h b12 b13 b15 b16
theorem t1158 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1159 h r1 r2 r3 r4 r7 r8 r9 r10 r14 r17 b0 b5 b19
  · exact t1160 h r1 r2 r3 r4 r7 r8 r9 r10 r14 b0 b5 b17 b19
theorem t1157 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x549516 h r2 r3 r7 r9 r13 r14 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x543384 h r3 r4 r7 r9 r11 r14 r19)
  exact f1x305152 h b11 b13 b15 b18
theorem t1156 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1157 h r1 r2 r3 r4 r7 r9 r10 r14 r19 b0 b5
  · exact t1158 h r1 r2 r3 r4 r7 r9 r10 r14 b0 b5 b19
theorem t1155 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1156 h r1 r2 r3 r4 r7 r9 r10 r14 b0 b5
  · exact t1165 h r1 r2 r3 r4 r7 r9 r10 b0 b5 b14
theorem t1154 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b5:B 0 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1155 h r1 r2 r3 r4 r7 r9 r10 b0 b5
  · exact t1182 h r1 r2 r3 r7 r9 r10 b0 b4 b5
theorem t1153 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1154 h r1 r2 r3 r7 r9 r10 b0 b5
  · exact t1195 h r1 r3 r7 r9 r10 b0 b2 b5
theorem t1152 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1153 h r1 r3 r7 r9 r10 b0 b5
  · exact t1216 h r1 r3 r7 r9 b0 b5 b10
theorem t1151 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x549516 h r2 r3 r7 r9 r13 r14 r19)
  exact f1x270656 h b6 b8 b13 b18
end A5.App.FQuadSeven
