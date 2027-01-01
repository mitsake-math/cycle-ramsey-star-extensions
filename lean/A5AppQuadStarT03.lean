import A5AppQuadStarT02
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1154 (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x210176 h r8 r10 r12 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x124160 h r8 r10 r13 r14 r15 r16)
  exact f1x20520 h b3 b5 b12 b14
theorem t1153 (r1:R 0 2) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x32905 h b0 b3 b7 b15)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x396 h b2 b3 b7 b8)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1188 h b2 b5 b7 b10)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1154 h r1 r8 r9 r10 r13 r15 r16 r17 b0 b2 b3 b4 b5 b7
  · exact t1155 h r1 r8 r9 r10 r15 r16 r17 b0 b2 b3 b4 b5 b7 b13
theorem t1152 (r1:R 0 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x639552 h r6 r9 r14 r15 r16 r19)
  exact f1x24624 h b4 b5 b13 b14
theorem t1151 (r1:R 0 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x582272 h r7 r9 r13 r14 r15 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x631872 h r6 r10 r13 r15 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x729408 h r6 r8 r13 r16 r17 r19)
  exact f1x132101 h b0 b2 b10 b17
theorem t1150 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x327692 h b2 b3 b16 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1151 h r1 r7 r8 r9 r13 r15 r16 r19 b0 b2 b3 b4 b5 b18
  · exact t1152 h r1 r7 r8 r9 r15 r16 r19 b0 b2 b3 b4 b5 b13 b18
theorem t1149 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x925888 h r6 r7 r13 r17 r18 r19)
  exact f1x525321 h b0 b3 b10 b19
theorem t1148 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x797824 h r7 r10 r11 r13 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x404736 h r8 r10 r11 r13 r17 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t1147 (r1:R 0 2) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t1148 h r1 r6 r7 r10 r11 r12 r13 r18 b0 b2 b3 b4 b5 b14
  · exact t1149 h r1 r6 r7 r11 r12 r13 r18 b0 b2 b3 b4 b5 b10 b14
theorem t1146 (r1:R 0 2) (r7:R 1 3) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x418176 h r7 r8 r13 r14 r17 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x475456 h r6 r8 r14 r16 r17 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x920128 h r6 r9 r11 r17 r18 r19)
  exact f1x10260 h b2 b4 b11 b13
theorem t1145 (r1:R 0 2) (r7:R 1 3) (r10:R 1 6) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x320640 h r7 r10 r13 r14 r15 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x314880 h r9 r10 r11 r14 r15 r18)
  exact f1x10260 h b2 b4 b11 b13
theorem t1144 (r1:R 0 2) (r7:R 1 3) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x349312 h r7 r10 r12 r14 r16 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x868544 h r6 r7 r14 r16 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x475456 h r6 r8 r14 r16 r17 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t1143 (r1:R 0 2) (r7:R 1 3) (r10:R 1 6) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1144 h r1 r7 r10 r14 r16 r18 b0 b2 b3 b4 b5
  · exact t1145 h r1 r7 r10 r14 r18 b0 b2 b3 b4 b5 b16
end A5.App.FQuadStar
