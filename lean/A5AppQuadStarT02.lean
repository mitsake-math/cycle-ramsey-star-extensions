import A5AppQuadStarT01
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1166 (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x631872 h r6 r10 r13 r15 r16 r19)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t1167 h r6 r9 r10 r12 r13 r16 r19 b0 b1 b4 b5 b14 b15
  · exact t1168 h r6 r9 r10 r13 r16 r19 b0 b1 b4 b5 b12 b14 b15
theorem t1165 (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x609024 h r8 r9 r11 r14 r16 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x868544 h r6 r7 r14 r16 r18 r19)
  exact f1x294932 h b2 b4 b15 b18
theorem t1164 (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x32905 h b0 b3 b7 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x868544 h r6 r7 r14 r16 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x614784 h r7 r8 r13 r14 r16 r19)
  exact f1x270346 h b1 b3 b13 b18
theorem t1163 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x70220 h r2 r3 r6 r9 r12 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x540876 h r2 r3 r6 r7 r14 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x591372 h r2 r3 r9 r10 r16 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x614412 h r2 r3 r13 r14 r16 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264780 h r2 r3 r6 r9 r11 r18)
  exact f1x266258 h b1 b4 b12 b18
theorem t1162 (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t1163 h r2 r3 r6 r9 r14 r16 r19 b0 b1 b4 b5 b15
  · exact t1164 h r2 r6 r9 r14 r16 r19 b0 b1 b3 b4 b5 b15
theorem t1161 (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x639552 h r6 r9 r14 r15 r16 r19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t1162 h r2 r6 r9 r14 r16 r19 b0 b1 b4 b5 b15
  · exact t1165 h r6 r9 r14 r16 r19 b0 b1 b2 b4 b5 b15
theorem t1160 (r6:R 1 2) (r9:R 1 5) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t1161 h r6 r9 r14 r16 r19 b0 b1 b4 b5
  · exact t1166 h r6 r9 r16 r19 b0 b1 b4 b5 b14
theorem t1159 (r6:R 1 2) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1160 h r6 r9 r16 r19 b0 b1 b4 b5
  · exact t1169 h r6 r16 r19 b0 b1 b4 b5 b9
theorem t1158 (r6:R 1 2) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t1159 h r6 r16 r19 b0 b1 b4 b5
  · exact t1172 h r6 r16 b0 b1 b4 b5 b19
theorem t1157 (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1158 h r6 r16 b0 b1 b4 b5
  · exact t1175 h r6 b0 b1 b4 b5 b16
theorem t1156 (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1157 h r6 b0 b1 b4 b5
  · exact t1182 h b0 b1 b4 b5 b6
theorem t1155 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x463936 h r6 r10 r12 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x725568 h r6 r9 r12 r16 r17 r19)
  exact f1x786480 h b4 b5 b18 b19
end A5.App.FQuadStar
