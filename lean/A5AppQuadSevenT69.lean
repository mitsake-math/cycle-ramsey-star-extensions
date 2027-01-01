import A5AppQuadSevenT68
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1210 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1211 h r1 r3 r7 r9 r10 r14 r16 b0 b2 b4 b5
  · exact t1212 h r1 r3 r7 r9 r10 r16 b0 b2 b4 b5 b14
theorem t1209 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1210 h r1 r3 r7 r9 r10 r16 b0 b2 b4 b5
  · exact t1213 h r1 r3 r7 r9 r10 b0 b2 b4 b5 b16
theorem t1208 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x557092 h b2 b5 b15 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x606610 h r1 r4 r7 r8 r14 r16 r19)
  exact f1x231428 h b2 b11 b15 b16 b17
theorem t1207 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x116234 h r1 r3 r9 r10 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t1206 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1207 h r1 r3 r4 r6 r7 r9 r10 r14 r15 b0 b2 b5 b11 b17
  · exact t1208 h r1 r3 r4 r6 r7 r9 r10 r14 b0 b2 b5 b11 b15 b17
theorem t1205 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x557092 h b2 b5 b15 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52760 h r3 r4 r9 r10 r11 r14 r15)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t1204 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1203 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1204 h r1 r3 r4 r7 r9 r10 r11 r19 b0 b2 b5 b17
  · exact t1205 h r1 r3 r4 r7 r9 r10 r11 b0 b2 b5 b17 b19
theorem t1202 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b17:B 3 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1203 h r1 r3 r4 r7 r9 r10 r11 b0 b2 b5 b17
  · exact t1206 h r1 r3 r4 r7 r9 r10 b0 b2 b5 b11 b17
theorem t1201 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b11:B 2 3) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x18468 h b2 b5 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x152216 h r3 r4 r7 r9 r12 r14 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x180824 h r3 r4 r6 r9 r14 r15 r17)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  exact f1x333824 h b11 b12 b16 b18
theorem t1200 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x142616 h r3 r4 r8 r10 r11 r13 r17)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1199 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  exact f1x1114148 h b2 b5 b16 b20
end A5.App.FQuadSeven
