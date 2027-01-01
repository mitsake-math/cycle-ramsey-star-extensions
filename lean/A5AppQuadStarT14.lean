import A5AppQuadStarT13
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1022 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x91141 h r0 r2 r10 r13 r14 r16)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t1023 h r0 r2 r3 r10 r12 r13 r16 b1 b4 b5 b14
  · exact t1026 h r0 r2 r3 r10 r13 r16 b1 b4 b5 b12 b14
theorem t1021 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1022 h r0 r2 r3 r10 r13 r16 b1 b4 b5
  · exact t1027 h r0 r2 r3 r10 r13 b1 b4 b5 b16
theorem t1020 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r13:R 2 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t1021 h r0 r2 r3 r10 r13 b1 b4 b5
  · exact t1028 h r0 r2 r3 r13 b1 b4 b5 b10
theorem t1019 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1020 h r0 r2 r3 r13 b1 b4 b5
  · exact t1033 h r0 r2 r3 b1 b4 b5 b13
theorem t1018 (r0:R 0 1) (r2:R 0 3) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t1019 h r0 r2 r3 b1 b4 b5
  · exact t1042 h r0 r2 b1 b3 b4 b5
theorem t1017 (r0:R 0 1) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t1018 h r0 r2 b1 b4 b5
  · exact t1055 h r0 b1 b2 b4 b5
theorem t1016 (r0:R 0 1) (r1:R 0 2) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x396 h b2 b3 b7 b8)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x213507 h r0 r1 r9 r14 r16 r17)
  exact f1x18468 h b2 b5 b11 b14
theorem t1015 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x6156 h b2 b3 b11 b12)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x213507 h r0 r1 r9 r14 r16 r17)
  exact f1x20520 h b3 b5 b12 b14
theorem t1014 (r0:R 0 1) (r1:R 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x557092 h b2 b5 b15 b19)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x163880 h b3 b5 b15 b17)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t1015 h r0 r1 r7 r16 r17 r18 r19 b2 b3 b4 b5 b15
  · exact t1016 h r0 r1 r16 r17 r18 r19 b2 b3 b4 b5 b7 b15
theorem t1013 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x560131 h r0 r1 r10 r11 r15 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x168963 h r0 r1 r10 r12 r15 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t1012 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x106755 h r0 r1 r8 r13 r15 r16)
  exact f1x327692 h b2 b3 b16 b18
theorem t1011 (r0:R 0 1) (r1:R 0 2) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1012 h r0 r1 r7 r8 r10 r13 r15 b2 b3 b4 b5 b9
  · exact t1013 h r0 r1 r7 r8 r10 r15 b2 b3 b4 b5 b9 b13
end A5.App.FQuadStar
