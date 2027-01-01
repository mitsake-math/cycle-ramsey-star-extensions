import A5AppQuadSevenT25
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1726 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x30722 h b1 b11 b12 b13 b14)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1727 h r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r18 b0 b1 b12 b13 b14
  · exact t1728 h r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 b0 b1 b12 b13 b14 b18
theorem t1725 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1724 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1098068 h r2 r4 r6 r8 r14 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x574036 h r2 r4 r6 r9 r14 r15 r19)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1723 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1724 h r2 r3 r4 r5 r6 r7 r8 r9 r14 r15 b0 b1 b11 b12 b13
  · exact t1725 h r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b1 b11 b12 b13 b15
theorem t1722 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x543508 h r2 r4 r8 r9 r11 r14 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1721 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1722 h r2 r3 r4 r5 r6 r7 r8 r9 r11 r14 b0 b1 b12 b13
  · exact t1723 h r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b1 b11 b12 b13
theorem t1720 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1721 h r2 r3 r4 r5 r6 r7 r8 r9 r14 b0 b1 b12 b13
  · exact t1726 h r2 r3 r4 r5 r6 r7 r8 r9 b0 b1 b12 b13 b14
theorem t1719 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x575488 h b11 b14 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1581260 h r2 r3 r6 r7 r13 r19 r20)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1718 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1089892 h r2 r5 r6 r8 r13 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x304228 h r2 r5 r6 r10 r13 r15 r18)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1717 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1718 h r2 r3 r4 r5 r6 r7 r8 r10 r13 r15 b0 b1 b11 b12 b14
  · exact t1719 h r2 r3 r4 r5 r6 r7 r8 r10 r13 b0 b1 b11 b12 b14 b15
theorem t1716 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  exact f1x1331200 h b12 b14 b18 b20
theorem t1715 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1716 h r2 r3 r4 r5 r6 r7 r8 r10 r11 r13 b0 b1 b12 b14
  · exact t1717 h r2 r3 r4 r5 r6 r7 r8 r10 r13 b0 b1 b11 b12 b14
end A5.App.FQuadSeven
