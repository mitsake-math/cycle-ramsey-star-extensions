import A5AppQuadSevenT66
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1234 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b9:B 1 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1235 h r1 r3 r4 r6 r7 r8 r10 b0 b9
  · exact t1262 h r1 r3 r4 r6 r7 r10 b0 b8 b9
theorem t1233 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b9:B 1 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1234 h r1 r3 r4 r6 r7 r10 b0 b9
  · exact t1275 h r1 r3 r4 r7 r10 b0 b6 b9
theorem t1232 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b9:B 1 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1233 h r1 r3 r4 r7 r10 b0 b9
  · exact t1296 h r1 r3 r7 r10 b0 b4 b9
theorem t1231 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (b0:B 0 1) (b9:B 1 5) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1232 h r1 r3 r7 r10 b0 b9
  · exact t1311 h r1 r3 r7 b0 b9 b10
theorem t1230 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1197088 h b5 b10 b14 b17 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x672800 h b5 b10 b14 b17 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  exact f1x184320 h b12 b14 b15 b17
theorem t1229 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1590304 h b5 b10 b14 b19 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  exact f1x575488 h b11 b14 b15 b19
theorem t1228 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x24624 h b4 b5 b13 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x660114 h r1 r4 r7 r9 r12 r17 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x658008 h r3 r4 r6 r9 r11 r17 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t1227 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r17:R 3 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1228 h r1 r3 r6 r7 r9 r17 r19 b0 b5 b10 b14
  · exact t1229 h r1 r3 r6 r7 r9 r17 b0 b5 b10 b14 b19
theorem t1226 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1227 h r1 r3 r6 r7 r9 r17 b0 b5 b10 b14
  · exact t1230 h r1 r3 r6 r7 r9 b0 b5 b10 b14 b17
theorem t1225 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x1704992 h b5 b10 b17 b19 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x574098 h r1 r4 r7 r9 r14 r15 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1224 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (r20:R 5 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1098378 h r1 r3 r7 r9 r14 r15 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x165120 h b8 b10 b15 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  exact f1x333824 h b11 b12 b16 b18
theorem t1223 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t1224 h r1 r2 r3 r7 r9 r14 r20 b0 b5 b10 b17
  · exact t1225 h r1 r2 r3 r7 r9 r14 b0 b5 b10 b17 b20
end A5.App.FQuadSeven
