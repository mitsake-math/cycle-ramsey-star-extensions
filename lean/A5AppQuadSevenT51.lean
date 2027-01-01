import A5AppQuadSevenT50
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1426 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1425 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b20:B 5 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1426 h r1 r4 r5 r6 r7 r9 r15 r19 b0 b3 b8 b13 b20
  · exact t1427 h r1 r4 r5 r6 r7 r15 r19 b0 b3 b8 b9 b13 b20
theorem t1424 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1425 h r1 r4 r5 r6 r7 r15 r19 b0 b3 b8 b20
  · exact t1428 h r1 r4 r6 r7 r15 r19 b0 b3 b5 b8 b20
theorem t1423 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1424 h r1 r4 r6 r7 r15 r19 b0 b3 b8
  · exact t1429 h r1 r4 r6 r7 r19 b0 b3 b8 b15
theorem t1422 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1423 h r1 r4 r6 r7 r19 b0 b3 b8
  · exact t1432 h r1 r4 r7 r19 b0 b3 b6 b8
theorem t1421 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1422 h r1 r4 r7 r19 b0 b3 b8
  · exact t1439 h r1 r4 r7 b0 b3 b8 b19
theorem t1420 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x2117 h b0 b2 b6 b11)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1605842 h r1 r4 r6 r7 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  exact f1x1114148 h b2 b5 b16 b20
theorem t1419 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575314 h r1 r4 r7 r8 r11 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  exact f1x1310760 h b3 b5 b18 b20
theorem t1418 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x655372 h b2 b3 b17 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x163880 h b3 b5 b15 b17)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1419 h r1 r4 r7 r8 r10 r11 r15 r19 b0 b2 b3 b5 b17
  · exact t1420 h r1 r4 r7 r8 r10 r15 r19 b0 b2 b3 b5 b11 b17
theorem t1417 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  exact f1x1310760 h b3 b5 b18 b20
theorem t1416 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1184146 h r1 r4 r7 r8 r12 r17 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  exact f1x1114148 h b2 b5 b16 b20
theorem t1415 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x557092 h b2 b5 b15 b19)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1416 h r1 r4 r7 r8 r10 r12 r15 r17 b0 b2 b3 b5 b19
  · exact t1417 h r1 r4 r7 r8 r10 r15 r17 b0 b2 b3 b5 b12 b19
end A5.App.FQuadSeven
