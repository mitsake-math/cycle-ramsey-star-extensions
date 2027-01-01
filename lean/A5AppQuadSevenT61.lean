import A5AppQuadSevenT60
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1306 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1307 h r1 r3 r6 r7 r10 r16 b0 b4 b9 b13
  · exact t1310 h r1 r3 r6 r7 r10 b0 b4 b9 b13 b16
theorem t1305 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1376784 h b4 b9 b16 b18 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1304 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1090698 h r1 r3 r7 r10 r13 r15 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  exact f1x661504 h b11 b12 b17 b19
theorem t1303 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1304 h r1 r2 r3 r7 r10 r13 r20 b0 b4 b9 b16
  · exact t1305 h r1 r2 r3 r7 r10 r13 b0 b4 b9 b16 b20
theorem t1302 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1049121 h b0 b5 b9 b20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1090698 h r1 r3 r7 r10 r13 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  exact f1x575488 h b11 b14 b15 b19
theorem t1301 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t1300 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b12:B 2 4) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t1299 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x79016 h r3 r5 r7 r10 r12 r13 r16)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1300 h r1 r3 r5 r7 r8 r10 r13 r16 b0 b4 b9 b12 b19
  · exact t1301 h r1 r3 r5 r7 r10 r13 r16 b0 b4 b8 b9 b12 b19
theorem t1298 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x599178 h r1 r3 r7 r10 r13 r16 r19)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1299 h r1 r3 r5 r7 r10 r13 r16 b0 b4 b9 b19
  · exact t1302 h r1 r3 r7 r10 r13 r16 b0 b4 b5 b9 b19
theorem t1297 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1298 h r1 r3 r7 r10 r13 r16 b0 b4 b9
  · exact t1303 h r1 r3 r7 r10 r13 b0 b4 b9 b16
theorem t1296 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1297 h r1 r3 r7 r10 r13 b0 b4 b9
  · exact t1306 h r1 r3 r7 r10 b0 b4 b9 b13
theorem t1295 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x287884 h r2 r3 r7 r10 r13 r14 r18)
  exact f1x540992 h b6 b8 b14 b19
end A5.App.FQuadSeven
