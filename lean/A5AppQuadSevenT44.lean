import A5AppQuadSevenT43
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1510 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1511 h r1 r2 r3 r6 r8 r9 r10 r16 b0 b7 b15
  · exact t1518 h r1 r2 r3 r6 r8 r9 r10 b0 b7 b15 b16
theorem t1509 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1310760 h b3 b5 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638726 h r1 r2 r6 r8 r16 r19 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t1508 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t1507 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1508 h r1 r2 r6 r8 r9 r10 r15 r16 r17 r18 b0 b3 b4 b5 b7
  · exact t1509 h r1 r2 r6 r8 r9 r10 r15 r16 r17 b0 b3 b4 b5 b7 b18
theorem t1506 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t1505 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1506 h r1 r2 r3 r6 r8 r9 r10 r15 r16 r17 b0 b4 b5 b7
  · exact t1507 h r1 r2 r6 r8 r9 r10 r15 r16 r17 b0 b3 b4 b5 b7
theorem t1504 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1503 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b4:B 0 5) (b7:B 1 3) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1504 h r1 r2 r5 r6 r8 r9 r10 r15 r16 b0 b4 b7
  · exact t1505 h r1 r2 r6 r8 r9 r10 r15 r16 b0 b4 b5 b7
theorem t1502 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1189888 h b11 b13 b17 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t1501 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566790 h r1 r2 r9 r10 r13 r15 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1090822 h r1 r2 r8 r10 r13 r15 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x58148 h r2 r5 r8 r9 r13 r14 r15)
  exact f1x1132544 h b11 b14 b16 b20
theorem t1500 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1501 h r1 r2 r4 r5 r6 r8 r9 r10 r13 r15 b0 b7 b11 b16 b17
  · exact t1502 h r1 r2 r4 r5 r6 r8 r9 r10 r15 b0 b7 b11 b13 b16 b17
theorem t1499 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  exact f1x661504 h b11 b12 b17 b19
end A5.App.FQuadSeven
