import A5AppQuadSevenT34
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1618 (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x73008 h r4 r5 r8 r10 r11 r12 r16)
  exact f1x131233 h b0 b5 b7 b17
theorem t1617 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  exact f1x1065536 h b6 b9 b14 b20
theorem t1616 (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1617 h r1 r3 r4 r8 r10 r11 r16 b0 b2 b6 b7 b9
  · exact t1618 h r1 r4 r8 r10 r11 r16 b0 b2 b3 b6 b7 b9
theorem t1615 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x85272 h r3 r4 r8 r10 r11 r14 r16)
  exact f1x1065536 h b6 b9 b14 b20
theorem t1614 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x202002 h r1 r4 r8 r10 r12 r16 r17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1119494 h r1 r2 r8 r10 r12 r16 r20)
  exact f1x1180288 h b7 b9 b17 b20
theorem t1613 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1614 h r1 r2 r4 r8 r10 r11 r12 r16 b0 b6 b7 b9 b13
  · exact t1615 h r1 r2 r4 r8 r10 r11 r16 b0 b6 b7 b9 b12 b13
theorem t1612 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1119494 h r1 r2 r8 r10 r12 r16 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x79140 h r2 r5 r8 r10 r12 r13 r16)
  exact f1x1049121 h b0 b5 b9 b20
theorem t1611 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x206090 h r1 r3 r8 r10 r13 r16 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x91404 h r2 r3 r8 r10 r13 r14 r16)
  exact f1x147648 h b6 b7 b14 b17
theorem t1610 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t1611 h r1 r2 r3 r8 r10 r13 r16 b0 b6 b7 b9
  · exact t1612 h r1 r2 r8 r10 r13 r16 b0 b3 b6 b7 b9
theorem t1609 (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1610 h r1 r2 r8 r10 r13 r16 b0 b6 b7 b9
  · exact t1613 h r1 r2 r8 r10 r16 b0 b6 b7 b9 b13
theorem t1608 (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1609 h r1 r2 r8 r10 r16 b0 b6 b7 b9
  · exact t1616 h r1 r8 r10 r16 b0 b2 b6 b7 b9
theorem t1607 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x131233 h b0 b5 b7 b17)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  exact f1x166020 h b2 b7 b11 b15 b17
end A5.App.FQuadSeven
