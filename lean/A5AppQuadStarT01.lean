import A5AppQuadStarT00
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1178 (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x925888 h r6 r7 r13 r17 r18 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x418176 h r7 r8 r13 r14 r17 r18)
  exact f1x540682 h b1 b3 b14 b19
theorem t1177 (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x920128 h r6 r9 r11 r17 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x414336 h r7 r9 r12 r14 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x400896 h r9 r10 r11 r12 r17 r18)
  exact f1x17411 h b0 b1 b10 b14
theorem t1176 (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1177 h r6 r7 r9 r11 r17 r18 b0 b1 b4 b5 b16
  · exact t1178 h r6 r7 r11 r17 r18 b0 b1 b4 b5 b9 b16
theorem t1175 (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x65681 h b0 b4 b7 b16)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t1176 h r6 r7 r11 r17 r18 b0 b1 b4 b5 b16
  · exact t1179 h r6 r7 r11 r17 b0 b1 b4 b5 b16 b18
theorem t1174 (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x475456 h r6 r8 r14 r16 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x131233 h b0 b5 b7 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x70220 h r2 r3 r6 r9 r12 r16)
  exact f1x8707 h b0 b1 b9 b13
theorem t1173 (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x463936 h r6 r10 r12 r16 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x131233 h b0 b5 b7 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x349312 h r7 r10 r12 r14 r16 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x270540 h r2 r3 r6 r7 r13 r18)
  exact f1x24624 h b4 b5 b13 b14
theorem t1172 (r6:R 1 2) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t1173 h r6 r8 r10 r12 r16 r18 b0 b1 b4 b5 b19
  · exact t1174 h r6 r8 r12 r16 r18 b0 b1 b4 b5 b10 b19
theorem t1171 (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x855104 h r6 r10 r11 r16 r18 r19)
  exact f1x295552 h b7 b9 b15 b18
theorem t1170 (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b15:B 3 4) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x603264 h r7 r10 r12 r13 r16 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x729408 h r6 r8 r13 r16 r17 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x614784 h r7 r8 r13 r14 r16 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t1169 (r6:R 1 2) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x631872 h r6 r10 r13 r15 r16 r19)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t1170 h r6 r7 r10 r13 r16 r19 b0 b1 b4 b5 b9 b15
  · exact t1171 h r6 r10 r13 r16 r19 b0 b1 b4 b5 b7 b9 b15
theorem t1168 (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x729408 h r6 r8 r13 r16 r17 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t1167 (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x725568 h r6 r9 r12 r16 r17 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x603264 h r7 r10 r12 r13 r16 r19)
  exact f1x131233 h b0 b5 b7 b17
end A5.App.FQuadStar
