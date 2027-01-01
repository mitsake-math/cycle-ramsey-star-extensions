import A5AppQuadSevenT95
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t886 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x442883 h r0 r1 r9 r14 r15 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t885 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t886 h r0 r1 r6 r14 r15 r17 r18 b11 b12 b13 b16
  · exact t887 h r0 r1 r6 r14 r15 r18 b11 b12 b13 b16 b17
theorem t884 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x661504 h b11 b12 b17 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1585152 h b12 b13 b19 b20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1163337 h r0 r3 r6 r14 r15 r16 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  exact f1x790792 h b3 b8 b12 b18 b19
theorem t883 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163337 h r0 r3 r6 r14 r15 r16 r20)
  exact f1x1319440 h b4 b9 b13 b18 b20
theorem t882 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t883 h r0 r1 r6 r14 r15 r16 r19 b11 b12 b13 b18
  · exact t884 h r0 r1 r6 r14 r15 r16 b11 b12 b13 b18 b19
theorem t881 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  exact f1x10260 h b2 b4 b11 b13
theorem t880 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  exact f1x12312 h b3 b4 b12 b13
theorem t879 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t880 h r0 r1 r6 r14 r15 r16 r17 r18 b11 b12 b13
  · exact t881 h r0 r1 r6 r14 r15 r16 r18 b11 b12 b13 b17
theorem t878 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t879 h r0 r1 r6 r14 r15 r16 r18 b11 b12 b13
  · exact t882 h r0 r1 r6 r14 r15 r16 b11 b12 b13 b18
theorem t877 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t878 h r0 r1 r6 r14 r15 r16 b11 b12 b13
  · exact t885 h r0 r1 r6 r14 r15 b11 b12 b13 b16
theorem t876 (r0:R 0 1) (r1:R 0 2) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t877 h r0 r1 r6 r14 r15 b11 b12 b13
  · exact t888 h r0 r1 r14 r15 b6 b11 b12 b13
theorem t875 (r0:R 0 1) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t876 h r0 r1 r14 r15 b11 b12 b13
  · exact t893 h r0 r14 r15 b1 b11 b12 b13
end A5.App.FQuadSeven
