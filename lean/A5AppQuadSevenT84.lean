import A5AppQuadSevenT83
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1030 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t1029 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1030 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r15 r19 b0 b8 b12 b18
  · exact t1031 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r15 b0 b8 b12 b18 b19
theorem t1028 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1029 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r15 b0 b8 b12 b18
  · exact t1034 h r1 r2 r3 r4 r5 r6 r7 r9 r10 b0 b8 b12 b15 b18
theorem t1027 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b8:B 1 4) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1671168 h b15 b16 b19 b20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t1026 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x87564 h r2 r3 r9 r10 r12 r14 r16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1119308 h r2 r3 r6 r10 r12 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201320 h r3 r5 r6 r9 r12 r16 r17)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1025 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1026 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 r16 b0 b8 b15 b18 b19
  · exact t1027 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 b0 b8 b15 b16 b18 b19
theorem t1024 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x595090 h r1 r4 r7 r10 r12 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1023 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1024 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 r19 b0 b8 b15 b18
  · exact t1025 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 b0 b8 b15 b18 b19
theorem t1022 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b8:B 1 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1086114 h r1 r5 r7 r9 r12 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x54804 h r2 r4 r9 r10 r12 r14 r15)
  exact f1x221184 h b13 b14 b16 b17
theorem t1021 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b8:B 1 4) (b18:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1022 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 r15 b0 b8 b18
  · exact t1023 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 b0 b8 b15 b18
theorem t1020 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1021 h r1 r2 r3 r4 r5 r6 r7 r9 r10 r12 b0 b8 b18
  · exact t1028 h r1 r2 r3 r4 r5 r6 r7 r9 r10 b0 b8 b12 b18
theorem t1019 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  exact f1x661504 h b11 b12 b17 b19
end A5.App.FQuadSeven
