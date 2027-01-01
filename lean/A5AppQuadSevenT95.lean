import A5AppQuadSevenT94
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t898 (r0:R 0 1) (r14:R 2 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x110592 h b12 b13 b15 b16)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t899 h r0 r1 r14 r16 r18 b11 b12 b13 b15
  · exact t904 h r0 r14 r16 r18 b1 b11 b12 b13 b15
theorem t897 (r0:R 0 1) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  exact f1x1585152 h b12 b13 b19 b20
theorem t896 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  exact f1x1189888 h b11 b13 b17 b20
theorem t895 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x528418 h b1 b5 b12 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x115056 h r4 r5 r6 r8 r14 r15 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x311536 h r4 r5 r6 r7 r14 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163337 h r0 r3 r6 r14 r15 r16 r20)
  exact f1x1585152 h b12 b13 b19 b20
theorem t894 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t895 h r0 r4 r6 r14 r15 r16 b1 b11 b12 b13
  · exact t896 h r0 r4 r6 r14 r15 b1 b11 b12 b13 b16
theorem t893 (r0:R 0 1) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x14402 h b1 b6 b11 b12 b13)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t894 h r0 r4 r6 r14 r15 b1 b11 b12 b13
  · exact t897 h r0 r6 r14 r15 b1 b4 b11 b12 b13
theorem t892 (r0:R 0 1) (r1:R 0 2) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x1585152 h b12 b13 b19 b20
theorem t891 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x442883 h r0 r1 r9 r14 r15 r17 r18)
  exact f1x1189888 h b11 b13 b17 b20
theorem t890 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x529472 h b6 b10 b12 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x116234 h r1 r3 r9 r10 r14 r15 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x312838 h r1 r2 r9 r10 r14 r15 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x12312 h b3 b4 b12 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  exact f1x270656 h b6 b8 b13 b18
theorem t889 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t890 h r0 r1 r9 r14 r15 r16 b6 b11 b12 b13
  · exact t891 h r0 r1 r9 r14 r15 b6 b11 b12 b13 b16
theorem t888 (r0:R 0 1) (r1:R 0 2) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t889 h r0 r1 r9 r14 r15 b6 b11 b12 b13
  · exact t892 h r0 r1 r14 r15 b6 b9 b11 b12 b13
theorem t887 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1189888 h b11 b13 b17 b20)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  exact f1x198788 h b2 b7 b11 b16 b17
end A5.App.FQuadSeven
