import A5AppQuadSevenT67
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1222 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1049617 h b0 b4 b10 b20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1098378 h r1 r3 r7 r9 r14 r15 r20)
  exact f1x305152 h b11 b13 b15 b18
theorem t1221 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x524577 h b0 b5 b8 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x543384 h r3 r4 r7 r9 r11 r14 r19)
  exact f1x305152 h b11 b13 b15 b18
theorem t1220 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x181010 h r1 r4 r8 r9 r14 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  exact f1x110592 h b12 b13 b15 b16
theorem t1219 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x152216 h r3 r4 r7 r9 r12 r14 r17)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1220 h r1 r3 r4 r7 r8 r9 r14 r17 b0 b5 b10 b12 b18
  · exact t1221 h r1 r3 r4 r7 r9 r14 r17 b0 b5 b8 b10 b12 b18
theorem t1218 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1219 h r1 r3 r4 r7 r9 r14 r17 b0 b5 b10 b18
  · exact t1222 h r1 r3 r7 r9 r14 r17 b0 b4 b5 b10 b18
theorem t1217 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1218 h r1 r3 r7 r9 r14 r17 b0 b5 b10
  · exact t1223 h r1 r3 r7 r9 r14 b0 b5 b10 b17
theorem t1216 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1217 h r1 r3 r7 r9 r14 b0 b5 b10
  · exact t1226 h r1 r3 r7 r9 b0 b5 b10 b14
theorem t1215 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (r20:R 5 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  exact f1x294932 h b2 b4 b15 b18
theorem t1214 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r20:R 5 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t1213 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1114148 h b2 b5 b16 b20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1214 h r1 r3 r7 r9 r10 r11 r17 r20 b0 b2 b4 b5 b16
  · exact t1215 h r1 r3 r7 r9 r10 r17 r20 b0 b2 b4 b5 b11 b16
theorem t1212 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  exact f1x1179668 h b2 b4 b17 b20
theorem t1211 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x116234 h r1 r3 r9 r10 r14 r15 r16)
  exact f1x294932 h b2 b4 b15 b18
end A5.App.FQuadSeven
