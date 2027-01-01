import A5AppQuadSevenT35
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1606 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1605 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x103536 h r4 r5 r6 r10 r12 r15 r16)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1604 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623698 h r1 r4 r6 r10 r15 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1605 h r1 r4 r5 r6 r8 r10 r15 r16 b0 b2 b7 b9 b14 b19
  · exact t1606 h r1 r4 r6 r8 r10 r15 r16 b0 b2 b5 b7 b9 b14 b19
theorem t1603 (r1:R 0 2) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1604 h r1 r4 r6 r8 r10 r15 r16 b0 b2 b7 b9
  · exact t1607 h r1 r4 r6 r8 r10 r16 b0 b2 b7 b9 b15
theorem t1602 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x295552 h b7 b9 b15 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1049121 h b0 b5 b9 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x107810 h r1 r5 r8 r10 r13 r15 r16)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1180288 h b7 b9 b17 b20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1319440 h b4 b9 b13 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1601 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x332900 h r2 r5 r6 r10 r12 r16 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t1600 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1599 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x345350 h r1 r2 r8 r10 r14 r16 r18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1600 h r1 r2 r6 r8 r10 r16 r17 r18 b0 b7 b9 b14 b19
  · exact t1601 h r1 r2 r6 r8 r10 r16 r18 b0 b7 b9 b14 b17 b19
theorem t1598 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1599 h r1 r2 r6 r8 r10 r16 r18 b0 b7 b9
  · exact t1602 h r1 r2 r6 r8 r10 r16 b0 b7 b9 b18
theorem t1597 (r1:R 0 2) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1598 h r1 r2 r6 r8 r10 r16 b0 b7 b9
  · exact t1603 h r1 r6 r8 r10 r16 b0 b2 b7 b9
theorem t1596 (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1597 h r1 r6 r8 r10 r16 b0 b7 b9
  · exact t1608 h r1 r8 r10 r16 b0 b6 b7 b9
theorem t1595 (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1596 h r1 r8 r10 r16 b0 b7 b9
  · exact t1619 h r1 r8 r10 b0 b7 b9 b16
end A5.App.FQuadSeven
