import A5AppQuadStarT04
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1130 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41610 h r1 r3 r7 r9 r13 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x534026 h r1 r3 r9 r10 r13 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x74122 h r1 r3 r7 r8 r13 r16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x655562 h r1 r3 r6 r7 r17 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147850 h r1 r3 r7 r8 r14 r17)
  exact f1x16481 h b0 b5 b6 b14
theorem t1129 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1130 h r1 r3 r7 r9 r13 r19 b0 b2 b4 b5
  · exact t1131 h r1 r3 r7 r13 r19 b0 b2 b4 b5 b9
theorem t1128 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r13:R 2 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t1129 h r1 r3 r7 r13 r19 b0 b2 b4 b5
  · exact t1132 h r1 r3 r7 r13 b0 b2 b4 b5 b19
theorem t1127 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1128 h r1 r3 r7 r13 b0 b2 b4 b5
  · exact t1133 h r1 r3 r7 b0 b2 b4 b5 b13
theorem t1126 (r1:R 0 2) (r3:R 0 4) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t1127 h r1 r3 r7 b0 b2 b4 b5
  · exact t1136 h r1 r3 b0 b2 b4 b5 b7
theorem t1125 (r1:R 0 2) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t1126 h r1 r3 b0 b2 b4 b5
  · exact t1139 h r1 b0 b2 b3 b4 b5
theorem t1124 (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x140806 h r1 r2 r9 r10 r13 r17)
  exact f1x131233 h b0 b5 b7 b17
theorem t1123 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x32905 h b0 b3 b7 b15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x140806 h r1 r2 r9 r10 r13 r17)
  exact f1x163880 h b3 b5 b15 b17
theorem t1122 (r1:R 0 2) (r2:R 0 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1123 h r1 r2 r6 r9 r10 r18 r19 b0 b3 b4 b5 b8
  · exact t1124 h r1 r2 r9 r10 r18 r19 b0 b3 b4 b5 b6 b8
theorem t1121 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x65681 h b0 b4 b7 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x541062 h r1 r2 r7 r8 r14 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x136454 h r1 r2 r8 r10 r12 r17)
  exact f1x196656 h b4 b5 b16 b17
theorem t1120 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x328006 h r1 r2 r6 r8 r16 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x70406 h r1 r2 r8 r9 r12 r16)
  exact f1x262665 h b0 b3 b9 b18
theorem t1119 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1120 h r1 r2 r6 r8 r12 r14 r16 b0 b3 b4 b5 b13
  · exact t1121 h r1 r2 r6 r8 r12 r14 b0 b3 b4 b5 b13 b16
end A5.App.FQuadStar
