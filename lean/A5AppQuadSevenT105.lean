import A5AppQuadSevenT104
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t778 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t779 h r0 r1 r6 r13 r14 r15 r16 b11 b12
  · exact t786 h r0 r1 r6 r13 r14 r15 b11 b12 b16
theorem t777 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t778 h r0 r1 r6 r13 r14 r15 b11 b12
  · exact t791 h r0 r1 r13 r14 r15 b6 b11 b12
theorem t776 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t777 h r0 r1 r13 r14 r15 b11 b12
  · exact t802 h r0 r13 r14 r15 b1 b11 b12
theorem t775 (r0:R 0 1) (r13:R 2 5) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t776 h r0 r13 r14 r15 b11 b12
  · exact t825 h r0 r13 r15 b11 b12 b14
theorem t774 (r0:R 0 1) (r13:R 2 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t775 h r0 r13 r15 b11 b12
  · exact t848 h r0 r13 b11 b12 b15
theorem t773 (r0:R 0 1) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t774 h r0 r13 b11 b12
  · exact t873 h r0 b11 b12 b13
theorem t772 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t771 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x803028 h r2 r4 r6 r7 r14 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  exact f1x35136 h b6 b8 b11 b15
theorem t770 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1132544 h b11 b14 b16 b20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1189888 h b11 b13 b17 b20)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1474560 h b15 b17 b18 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x1671168 h b15 b16 b19 b20)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t771 h r0 r2 r4 r7 r12 r13 r14 r18 r19 b11 b15 b16 b17 b20
  · exact t772 h r0 r2 r7 r12 r13 r14 r18 r19 b4 b11 b15 b16 b17 b20
theorem t769 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  exact f1x68160 h b6 b9 b11 b16
theorem t768 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  exact f1x165120 h b8 b10 b15 b17
theorem t767 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r20:R 5 6) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x221184 h b13 b14 b16 b17)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t768 h r0 r1 r2 r7 r12 r14 r18 r20 b11 b13 b15 b16 b17
  · exact t769 h r0 r2 r7 r12 r14 r18 r20 b1 b11 b13 b15 b16 b17
end A5.App.FQuadSeven
