import A5AppQuadSevenT49
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1438 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1857 h b0 b6 b8 b9 b10)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x595090 h r1 r4 r7 r10 r12 r16 r19)
  exact f1x68160 h b6 b9 b11 b16
theorem t1437 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  exact f1x1057856 h b6 b10 b13 b20
theorem t1436 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t1435 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x537748 h r2 r4 r7 r10 r12 r13 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  exact f1x1189888 h b11 b13 b17 b20
theorem t1434 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x595090 h r1 r4 r7 r10 r12 r16 r19)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1435 h r1 r2 r4 r7 r9 r10 r12 r19 b0 b3 b6 b8 b16 b17
  · exact t1436 h r1 r4 r7 r9 r10 r12 r19 b0 b2 b3 b6 b8 b16 b17
theorem t1433 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1434 h r1 r4 r7 r9 r10 r12 r19 b0 b3 b6 b8 b17
  · exact t1437 h r1 r4 r7 r9 r12 r19 b0 b3 b6 b8 b10 b17
theorem t1432 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1433 h r1 r4 r7 r9 r12 r19 b0 b3 b6 b8
  · exact t1438 h r1 r4 r7 r12 r19 b0 b3 b6 b8 b9
theorem t1431 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x299272 h b3 b8 b12 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1430 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x163880 h b3 b5 b15 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t1429 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1430 h r1 r2 r4 r6 r7 r18 r19 b0 b3 b8 b15
  · exact t1431 h r1 r2 r4 r6 r7 r19 b0 b3 b8 b15 b18
theorem t1428 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b8:B 1 4) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1427 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x311536 h r4 r5 r6 r7 r14 r15 r18)
  exact f1x221184 h b13 b14 b16 b17
end A5.App.FQuadSeven
