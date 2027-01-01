import A5AppQuadStarC07
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1190 (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x177664 h r9 r10 r12 r13 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x597504 h r9 r10 r11 r12 r16 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t1189 (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x11020 h r2 r3 r8 r9 r11 r13)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x210176 h r8 r10 r12 r13 r16 r17)
  exact f1x4169 h b0 b3 b6 b12
theorem t1188 (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t1189 h r2 r8 r9 r10 r11 r13 r14 r16 r17 b0 b1 b4 b5 b6 b7
  · exact t1190 h r2 r9 r10 r11 r13 r14 r16 r17 b0 b1 b4 b5 b6 b7 b8
theorem t1187 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x320640 h r7 r10 r13 r14 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x418176 h r7 r8 r13 r14 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x36870 h b1 b2 b12 b15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11020 h r2 r3 r8 r9 r11 r13)
  exact f1x133154 h b1 b5 b11 b17
theorem t1186 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x414336 h r7 r9 r12 r14 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x668288 h r7 r9 r12 r13 r17 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t1185 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x603264 h r7 r10 r12 r13 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x349312 h r7 r10 r12 r14 r16 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t1184 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1185 h r7 r9 r10 r12 r13 r14 r16 b0 b1 b4 b5 b6
  · exact t1186 h r7 r9 r10 r12 r13 r14 b0 b1 b4 b5 b6 b16
theorem t1183 (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t1184 h r7 r9 r10 r12 r13 r14 b0 b1 b4 b5 b6
  · exact t1187 h r7 r9 r10 r13 r14 b0 b1 b4 b5 b6 b12
theorem t1182 (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t1183 h r7 r9 r10 r13 r14 b0 b1 b4 b5 b6
  · exact t1188 h r9 r10 r13 r14 b0 b1 b4 b5 b6 b7
theorem t1181 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x540876 h r2 r3 r6 r7 r14 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x527436 h r2 r3 r6 r10 r11 r19)
  exact f1x17411 h b0 b1 b10 b14
theorem t1180 (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x668288 h r7 r9 r12 r13 r17 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x540876 h r2 r3 r6 r7 r14 r19)
  exact f1x24624 h b4 b5 b13 b14
theorem t1179 (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1180 h r6 r7 r8 r9 r11 r12 r17 r19 b0 b1 b4 b5 b16 b18
  · exact t1181 h r6 r7 r8 r11 r12 r17 r19 b0 b1 b4 b5 b9 b16 b18
end A5.App.FQuadStar
