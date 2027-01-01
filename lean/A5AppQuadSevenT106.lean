import A5AppQuadSevenT105
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t766 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  exact f1x165120 h b8 b10 b15 b17
theorem t765 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  exact f1x68160 h b6 b9 b11 b16
theorem t764 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r20:R 5 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x983040 h b16 b17 b18 b19)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t765 h r0 r2 r3 r7 r12 r13 r14 r18 r20 b11 b15 b16 b17 b19
  · exact t766 h r0 r2 r7 r12 r13 r14 r18 r20 b3 b11 b15 b16 b17 b19
theorem t763 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1581260 h r2 r3 r6 r7 r13 r19 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  exact f1x134208 h b6 b10 b11 b17
theorem t762 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  exact f1x99072 h b8 b9 b15 b16
theorem t761 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (r20:R 5 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t762 h r0 r1 r2 r7 r12 r13 r19 r20 b11 b15 b16 b17
  · exact t763 h r0 r2 r7 r12 r13 r19 r20 b1 b11 b15 b16 b17
theorem t760 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r20:R 5 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t761 h r0 r2 r7 r12 r13 r19 r20 b11 b15 b16 b17
  · exact t764 h r0 r2 r7 r12 r13 r20 b11 b15 b16 b17 b19
theorem t759 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r20:R 5 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t760 h r0 r2 r7 r12 r13 r20 b11 b15 b16 b17
  · exact t767 h r0 r2 r7 r12 r20 b11 b13 b15 b16 b17
theorem t758 (r0:R 0 1) (r12:R 2 4) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x231552 h b7 b11 b15 b16 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x231428 h b2 b11 b15 b16 b17)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t759 h r0 r2 r7 r12 r20 b11 b15 b16 b17
  · exact t770 h r0 r2 r7 r12 b11 b15 b16 b17 b20
theorem t757 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1114148 h b2 b5 b16 b20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1179668 h b2 b4 b17 b20)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198788 h b2 b7 b11 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t756 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1180288 h b7 b9 b17 b20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x198144 h b9 b10 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x983040 h b16 b17 b18 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  exact f1x1376784 h b4 b9 b16 b18 b20
theorem t755 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x582149 h r0 r2 r9 r13 r14 r15 r19)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x983040 h b16 b17 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  exact f1x1704992 h b5 b10 b17 b19 b20
end A5.App.FQuadSeven
