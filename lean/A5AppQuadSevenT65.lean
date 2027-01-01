import A5AppQuadSevenT64
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1258 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b9:B 1 5) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1474560 h b15 b17 b18 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x144660 h r2 r4 r8 r10 r12 r13 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x663892 h r2 r4 r6 r8 r13 r17 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1257 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x58644 h r2 r4 r8 r10 r13 r14 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566356 h r2 r4 r6 r10 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x173144 h r3 r4 r6 r10 r13 r15 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t1256 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1257 h r1 r2 r3 r4 r5 r6 r7 r8 r10 r13 r15 b0 b9 b16 b18 b20
  · exact t1258 h r1 r2 r3 r4 r5 r6 r7 r8 r10 r13 b0 b9 b15 b16 b18 b20
theorem t1255 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1254 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1255 h r1 r2 r3 r4 r5 r6 r7 r8 r10 r13 r18 b0 b9 b16 b20
  · exact t1256 h r1 r2 r3 r4 r5 r6 r7 r8 r10 r13 b0 b9 b16 b18 b20
theorem t1253 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1254 h r1 r2 r3 r4 r5 r6 r7 r8 r10 r13 b0 b9 b16 b20
  · exact t1259 h r1 r2 r3 r4 r5 r6 r7 r8 r10 b0 b9 b13 b16 b20
theorem t1252 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1251 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1056020 h r2 r4 r8 r10 r11 r12 r20)
  exact f1x110592 h b12 b13 b15 b16
theorem t1250 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1251 h r1 r2 r3 r4 r6 r7 r8 r10 r11 r20 b0 b9 b13 b16 b18
  · exact t1252 h r1 r2 r3 r4 r6 r7 r8 r10 r20 b0 b9 b11 b13 b16 b18
theorem t1249 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  exact f1x110592 h b12 b13 b15 b16
theorem t1248 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1249 h r1 r2 r3 r4 r6 r7 r8 r10 r18 r20 b0 b9 b13 b16
  · exact t1250 h r1 r2 r3 r4 r6 r7 r8 r10 r20 b0 b9 b13 b16 b18
theorem t1247 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1090698 h r1 r3 r7 r10 r13 r15 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  exact f1x661504 h b11 b12 b17 b19
end A5.App.FQuadSeven
