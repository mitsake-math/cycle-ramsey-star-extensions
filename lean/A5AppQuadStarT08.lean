import A5AppQuadStarT07
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1094 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x328006 h r1 r2 r6 r8 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x98890 h r1 r3 r6 r9 r15 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x74060 h r2 r3 r6 r8 r13 r16)
  exact f1x305152 h b11 b13 b15 b18
theorem t1093 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x68362 h r1 r3 r8 r9 r11 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x70406 h r1 r2 r8 r9 r12 r16)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1094 h r1 r2 r3 r6 r8 r9 r14 r16 b0 b4 b5 b10 b11 b12
  · exact t1095 h r1 r2 r3 r8 r9 r14 r16 b0 b4 b5 b6 b10 b11 b12
theorem t1092 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x83462 h r1 r2 r9 r10 r14 r16)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t1093 h r1 r2 r3 r8 r9 r14 r16 b0 b4 b5 b10
  · exact t1096 h r1 r2 r3 r9 r14 r16 b0 b4 b5 b8 b10
theorem t1091 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1092 h r1 r2 r3 r9 r14 r16 b0 b4 b5
  · exact t1097 h r1 r2 r3 r9 r14 b0 b4 b5 b16
theorem t1090 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t1091 h r1 r2 r3 r9 r14 b0 b4 b5
  · exact t1098 h r1 r2 r3 r9 b0 b4 b5 b14
theorem t1089 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1090 h r1 r2 r3 r9 b0 b4 b5
  · exact t1103 h r1 r2 r3 b0 b4 b5 b9
theorem t1088 (r1:R 0 2) (r2:R 0 3) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t1089 h r1 r2 r3 b0 b4 b5
  · exact t1112 h r1 r2 b0 b3 b4 b5
theorem t1087 (r1:R 0 2) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t1088 h r1 r2 b0 b4 b5
  · exact t1125 h r1 b0 b2 b4 b5
theorem t1086 (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t1087 h r1 b0 b4 b5
  · exact t1156 h b0 b1 b4 b5
theorem t1085 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b11:B 2 3) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x729408 h r6 r8 r13 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x475456 h r6 r8 r14 r16 r17 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t1084 (r0:R 0 1) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x217856 h r8 r9 r12 r14 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x177664 h r9 r10 r12 r13 r15 r17)
  exact f1x1320 h b3 b5 b8 b10
theorem t1083 (r0:R 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x34826 h b1 b3 b11 b15)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x6156 h b2 b3 b11 b12)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1084 h r0 r9 r12 r13 r14 r15 r16 r17 b1 b2 b3 b4 b5 b11
  · exact t1085 h r0 r12 r13 r14 r15 r16 r17 b1 b2 b3 b4 b5 b9 b11
end A5.App.FQuadStar
