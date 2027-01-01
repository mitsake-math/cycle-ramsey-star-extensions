import A5AppQuadSevenT42
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1522 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1184518 h r1 r2 r8 r9 r12 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x398854 h r1 r2 r9 r10 r12 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x144660 h r2 r4 r8 r10 r12 r13 r17)
  exact f1x305152 h b11 b13 b15 b18
theorem t1521 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1522 h r1 r2 r3 r4 r6 r8 r9 r10 r12 r17 b0 b7 b11 b15 b16
  · exact t1523 h r1 r2 r3 r4 r6 r8 r9 r10 r17 b0 b7 b11 b12 b15 b16
theorem t1520 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x396562 h r1 r4 r8 r10 r11 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x658194 h r1 r4 r8 r9 r11 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1519 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1520 h r1 r2 r3 r4 r6 r8 r9 r10 r11 r17 b0 b7 b15 b16
  · exact t1521 h r1 r2 r3 r4 r6 r8 r9 r10 r17 b0 b7 b11 b15 b16
theorem t1518 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1519 h r1 r2 r3 r4 r6 r8 r9 r10 r17 b0 b7 b15 b16
  · exact t1524 h r1 r2 r3 r4 r6 r8 r9 r10 b0 b7 b15 b16 b17
theorem t1517 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1638726 h r1 r2 r6 r8 r16 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1516 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1119494 h r1 r2 r8 r10 r12 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x595462 h r1 r2 r9 r10 r12 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x86820 h r2 r5 r8 r9 r12 r14 r16)
  exact f1x575488 h b11 b14 b15 b19
theorem t1515 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1516 h r1 r2 r3 r5 r6 r8 r9 r10 r12 r16 b0 b7 b11 b15 b17
  · exact t1517 h r1 r2 r3 r5 r6 r8 r9 r10 r16 b0 b7 b11 b12 b15 b17
theorem t1514 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x592674 h r1 r5 r8 r9 r11 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1513 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1514 h r1 r2 r3 r5 r6 r8 r9 r10 r11 r16 b0 b7 b15 b17
  · exact t1515 h r1 r2 r3 r5 r6 r8 r9 r10 r16 b0 b7 b11 b15 b17
theorem t1512 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x213770 h r1 r3 r8 r9 r14 r16 r17)
  exact f1x811008 h b13 b14 b18 b19
theorem t1511 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1512 h r1 r2 r3 r6 r8 r9 r10 r16 r17 b0 b7 b15
  · exact t1513 h r1 r2 r3 r6 r8 r9 r10 r16 b0 b7 b15 b17
end A5.App.FQuadSeven
