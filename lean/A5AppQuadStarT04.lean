import A5AppQuadStarT03
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1142 (r1:R 0 2) (r7:R 1 3) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t1143 h r1 r7 r10 r14 r18 b0 b2 b3 b4 b5
  · exact t1146 h r1 r7 r14 r18 b0 b2 b3 b4 b5 b10
theorem t1141 (r1:R 0 2) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t1142 h r1 r7 r14 r18 b0 b2 b3 b4 b5
  · exact t1147 h r1 r7 r18 b0 b2 b3 b4 b5 b14
theorem t1140 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t1141 h r1 r7 r18 b0 b2 b3 b4 b5
  · exact t1150 h r1 r7 b0 b2 b3 b4 b5 b18
theorem t1139 (r1:R 0 2) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t1140 h r1 r7 b0 b2 b3 b4 b5
  · exact t1153 h r1 b0 b2 b3 b4 b5 b7
theorem t1138 (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x68362 h r1 r3 r8 r9 r11 r16)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x534026 h r1 r3 r9 r10 r13 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t1137 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x98890 h r1 r3 r6 r9 r15 r16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x68362 h r1 r3 r8 r9 r11 r16)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x534026 h r1 r3 r9 r10 r13 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t1136 (r1:R 0 2) (r3:R 0 4) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1188 h b2 b5 b7 b10)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1137 h r1 r3 r6 r9 r10 r16 r17 b0 b2 b4 b5 b7
  · exact t1138 h r1 r3 r9 r10 r16 r17 b0 b2 b4 b5 b6 b7
theorem t1135 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x147850 h r1 r3 r7 r8 r14 r17)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x527498 h r1 r3 r7 r10 r11 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t1134 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x264842 h r1 r3 r7 r9 r11 r18)
  exact f1x66053 h b0 b2 b9 b16
theorem t1133 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t1134 h r1 r3 r6 r7 r11 r14 r18 b0 b2 b4 b5 b13
  · exact t1135 h r1 r3 r6 r7 r11 r14 b0 b2 b4 b5 b13 b18
theorem t1132 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r13:R 2 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x74122 h r1 r3 r7 r8 r13 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41610 h r1 r3 r7 r9 r13 r15)
  exact f1x557092 h b2 b5 b15 b19
theorem t1131 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x74122 h r1 r3 r7 r8 r13 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x729098 h r1 r3 r13 r16 r17 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x33029 h b0 b2 b8 b15)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x527498 h r1 r3 r7 r10 r11 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x50314 h r1 r3 r7 r10 r14 r15)
  exact f1x18468 h b2 b5 b11 b14
end A5.App.FQuadStar
