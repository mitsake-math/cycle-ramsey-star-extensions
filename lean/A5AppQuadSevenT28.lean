import A5AppQuadSevenT27
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1702 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t1703 h r2 r3 r4 r5 r6 r7 r9 r10 r12 r16 b0 b1 b11 b13 b14
  · exact t1704 h r2 r3 r4 r5 r6 r7 r9 r10 r12 b0 b1 b11 b13 b14 b16
theorem t1701 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537252 h r2 r5 r7 r9 r12 r13 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  exact f1x575488 h b11 b14 b15 b19
theorem t1700 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1701 h r2 r3 r4 r5 r6 r7 r9 r10 r12 r13 b0 b1 b11 b14
  · exact t1702 h r2 r3 r4 r5 r6 r7 r9 r10 r12 b0 b1 b11 b13 b14
theorem t1699 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531988 h r2 r4 r9 r10 r11 r12 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t1698 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1699 h r2 r3 r4 r5 r6 r7 r9 r10 r11 r12 b0 b1 b14
  · exact t1700 h r2 r3 r4 r5 r6 r7 r9 r10 r12 b0 b1 b11 b14
theorem t1697 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x152216 h r3 r4 r7 r9 r12 r14 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x53936 h r4 r5 r7 r9 r12 r14 r15)
  exact f1x1474560 h b15 b17 b18 b20
theorem t1696 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1697 h r2 r3 r4 r5 r6 r7 r9 r12 r14 b0 b1
  · exact t1698 h r2 r3 r4 r5 r6 r7 r9 r12 b0 b1 b14
theorem t1695 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t1696 h r2 r3 r4 r5 r6 r7 r9 r12 b0 b1
  · exact t1705 h r2 r3 r4 r5 r6 r7 r12 b0 b1 b9
theorem t1694 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1695 h r2 r3 r4 r5 r6 r7 r12 b0 b1
  · exact t1712 h r2 r3 r4 r5 r6 r7 b0 b1 b12
theorem t1693 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t1694 h r2 r3 r4 r5 r6 r7 b0 b1
  · exact t1729 h r2 r3 r4 r5 r6 b0 b1 b7
theorem t1692 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1693 h r2 r3 r4 r5 r6 b0 b1
  · exact t1756 h r2 r3 r4 r6 b0 b1 b5
theorem t1691 (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1692 h r2 r3 r4 r6 b0 b1
  · exact t1785 h r2 r3 r6 b0 b1 b4
end A5.App.FQuadSeven
