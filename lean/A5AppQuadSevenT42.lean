import A5AppQuadSevenT41
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1534 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x32905 h b0 b3 b7 b15)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1535 h r1 r2 r4 r8 r9 r10 r11 r12 r15 b0 b3 b6 b7
  · exact t1536 h r1 r2 r8 r9 r10 r11 r12 r15 b0 b3 b4 b6 b7
theorem t1533 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x811008 h b13 b14 b18 b19
theorem t1532 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1531 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x396810 h r1 r3 r9 r10 r11 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1530 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x536076 h r2 r3 r9 r10 r11 r13 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1531 h r1 r2 r3 r8 r9 r10 r11 r13 r17 b0 b6 b7 b19 b20
  · exact t1532 h r1 r2 r3 r8 r9 r10 r11 r13 b0 b6 b7 b17 b19 b20
theorem t1529 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1530 h r1 r2 r3 r8 r9 r10 r11 r13 b0 b6 b7
  · exact t1533 h r1 r2 r3 r8 r9 r10 r11 b0 b6 b7 b13
theorem t1528 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1529 h r1 r2 r3 r8 r9 r10 r11 b0 b6 b7
  · exact t1534 h r1 r2 r8 r9 r10 r11 b0 b3 b6 b7
theorem t1527 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1528 h r1 r2 r8 r9 r10 r11 b0 b6 b7
  · exact t1537 h r1 r2 r8 r9 r10 b0 b6 b7 b11
theorem t1526 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1474560 h b15 b17 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1575252 h r2 r4 r6 r8 r11 r19 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1525 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1524 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x231552 h b7 b11 b15 b16 b17)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1525 h r1 r2 r3 r4 r5 r6 r8 r9 r10 r11 r18 b0 b7 b15 b16 b17
  · exact t1526 h r1 r2 r3 r4 r5 r6 r8 r9 r10 r11 b0 b7 b15 b16 b17 b18
theorem t1523 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  exact f1x1671168 h b15 b16 b19 b20
end A5.App.FQuadSeven
