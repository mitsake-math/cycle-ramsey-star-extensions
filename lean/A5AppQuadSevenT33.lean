import A5AppQuadSevenT32
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1642 (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1643 h r1 r2 r6 r9 r10 r15 r18 b0 b7 b8
  · exact t1646 h r1 r2 r6 r9 r10 r15 b0 b7 b8 b18
theorem t1641 (r1:R 0 2) (r6:R 1 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1642 h r1 r2 r6 r9 r10 r15 b0 b7 b8
  · exact t1647 h r1 r6 r9 r10 r15 b0 b2 b7 b8
theorem t1640 (r1:R 0 2) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t1641 h r1 r6 r9 r10 r15 b0 b7 b8
  · exact t1652 h r1 r9 r10 r15 b0 b6 b7 b8
theorem t1639 (r1:R 0 2) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1640 h r1 r9 r10 r15 b0 b7 b8
  · exact t1663 h r1 r9 r10 b0 b7 b8 b15
theorem t1638 (r1:R 0 2) (r9:R 1 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1639 h r1 r9 r10 b0 b7 b8
  · exact t1674 h r1 r9 b0 b7 b8 b10
theorem t1637 (r1:R 0 2) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1638 h r1 r9 b0 b7 b8
  · exact t1681 h r1 b0 b7 b8 b9
theorem t1636 (r1:R 0 2) (r6:R 1 2) (r8:R 1 4) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x65681 h b0 b4 b7 b16)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1115264 h b7 b10 b16 b20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x198144 h b9 b10 b16 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1212754 h r1 r4 r6 r8 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  exact f1x295552 h b7 b9 b15 b18
theorem t1635 (r1:R 0 2) (r6:R 1 2) (r8:R 1 4) (r16:R 3 5) (b0:B 0 1) (b5:B 0 6) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1049121 h b0 b5 b9 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638726 h r1 r2 r6 r8 r16 r19 r20)
  exact f1x787968 h b9 b10 b18 b19
theorem t1634 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1180288 h b7 b9 b17 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1638726 h r1 r2 r6 r8 r16 r19 r20)
  exact f1x558208 h b7 b10 b15 b19
theorem t1633 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1116520 h r3 r5 r6 r8 r11 r16 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t1632 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1633 h r1 r5 r6 r8 r16 r17 b0 b7 b9 b10
  · exact t1634 h r1 r5 r6 r8 r16 b0 b7 b9 b10 b17
theorem t1631 (r1:R 0 2) (r6:R 1 2) (r8:R 1 4) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1632 h r1 r5 r6 r8 r16 b0 b7 b9 b10
  · exact t1635 h r1 r6 r8 r16 b0 b5 b7 b9 b10
end A5.App.FQuadSeven
