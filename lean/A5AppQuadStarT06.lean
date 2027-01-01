import A5AppQuadStarT05
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1118 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x131233 h b0 b5 b7 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270726 h r1 r2 r7 r8 r13 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41734 h r1 r2 r8 r9 r13 r15)
  exact f1x163880 h b3 b5 b15 b17
theorem t1117 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x270726 h r1 r2 r7 r8 r13 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x925702 h r1 r2 r13 r17 r18 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x32905 h b0 b3 b7 b15)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x328006 h r1 r2 r6 r8 r16 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x136454 h r1 r2 r8 r10 r12 r17)
  exact f1x525321 h b0 b3 b10 b19
theorem t1116 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41734 h r1 r2 r8 r9 r13 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x140806 h r1 r2 r9 r10 r13 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x32905 h b0 b3 b7 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270726 h r1 r2 r7 r8 r13 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x655686 h r1 r2 r6 r8 r17 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x541062 h r1 r2 r7 r8 r14 r19)
  exact f1x16481 h b0 b5 b6 b14
theorem t1115 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1116 h r1 r2 r8 r9 r13 r17 b0 b3 b4 b5
  · exact t1117 h r1 r2 r8 r13 r17 b0 b3 b4 b5 b9
theorem t1114 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t1115 h r1 r2 r8 r13 r17 b0 b3 b4 b5
  · exact t1118 h r1 r2 r8 r13 b0 b3 b4 b5 b17
theorem t1113 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1114 h r1 r2 r8 r13 b0 b3 b4 b5
  · exact t1119 h r1 r2 r8 b0 b3 b4 b5 b13
theorem t1112 (r1:R 0 2) (r2:R 0 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t1113 h r1 r2 r8 b0 b3 b4 b5
  · exact t1122 h r1 r2 b0 b3 b4 b5 b8
theorem t1111 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x614412 h r2 r3 r13 r14 r16 r19)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x475146 h r1 r3 r14 r16 r17 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t1110 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x50314 h r1 r3 r7 r10 r14 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x21644 h r2 r3 r7 r10 r12 r14)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x270726 h r1 r2 r7 r8 r13 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x417804 h r2 r3 r13 r14 r17 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x527498 h r1 r3 r7 r10 r11 r19)
  exact f1x35136 h b6 b8 b11 b15
theorem t1109 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x16481 h b0 b5 b6 b14)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t1110 h r1 r2 r3 r7 r10 r13 r14 b0 b4 b5 b6 b9
  · exact t1111 h r1 r2 r3 r10 r13 r14 b0 b4 b5 b6 b7 b9
theorem t1108 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x131233 h b0 b5 b7 b17)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x196656 h b4 b5 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x74122 h r1 r3 r7 r8 r13 r16)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x50314 h r1 r3 r7 r10 r14 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x541062 h r1 r2 r7 r8 r14 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t1107 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x655562 h r1 r3 r6 r7 r17 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x527436 h r2 r3 r6 r10 r11 r19)
  exact f1x6528 h b7 b8 b11 b12
end A5.App.FQuadStar
