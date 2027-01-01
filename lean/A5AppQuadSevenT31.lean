import A5AppQuadSevenT30
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1666 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (r19:R 4 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r11 => f0x593418 h r1 r3 r9 r10 r11 r16 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x595462 h r1 r2 r9 r10 r12 r16 r19)
  exact f1x6528 h b7 b8 b11 b12
theorem t1665 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1666 h r1 r2 r3 r6 r9 r10 r16 r19 b0 b7 b8 b15
  · exact t1667 h r1 r2 r3 r6 r9 r10 r16 b0 b7 b8 b15 b19
theorem t1664 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1665 h r1 r2 r3 r6 r9 r10 r16 b0 b7 b8 b15
  · exact t1668 h r1 r2 r3 r6 r9 r10 b0 b7 b8 b15 b16
theorem t1663 (r1:R 0 2) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x32905 h b0 b3 b7 b15)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1664 h r1 r2 r3 r6 r9 r10 b0 b7 b8 b15
  · exact t1671 h r1 r2 r3 r9 r10 b0 b6 b7 b8 b15
theorem t1662 (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  exact f1x131233 h b0 b5 b7 b17
theorem t1661 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52760 h r3 r4 r9 r10 r11 r14 r15)
  exact f1x540992 h b6 b8 b14 b19
theorem t1660 (r1:R 0 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1661 h r1 r3 r4 r9 r10 r11 r15 b0 b2 b6 b7 b8
  · exact t1662 h r1 r3 r9 r10 r11 r15 b0 b2 b4 b6 b7 b8
theorem t1659 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x560658 h r1 r4 r9 r10 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52760 h r3 r4 r9 r10 r11 r14 r15)
  exact f1x540992 h b6 b8 b14 b19
theorem t1658 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566790 h r1 r2 r9 r10 r13 r15 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t1657 (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x6528 h b7 b8 b11 b12)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1658 h r1 r2 r3 r9 r10 r11 r13 r15 b0 b6 b7 b8 b12
  · exact t1659 h r1 r2 r3 r9 r10 r11 r15 b0 b6 b7 b8 b12 b13
theorem t1656 (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566790 h r1 r2 r9 r10 r13 r15 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  exact f1x524577 h b0 b5 b8 b19
theorem t1655 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x54804 h r2 r4 r9 r10 r12 r14 r15)
  exact f1x147648 h b6 b7 b14 b17
end A5.App.FQuadSeven
