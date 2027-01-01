import A5AppQuadSevenT106
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t754 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t755 h r0 r2 r9 r12 r13 r14 r15 b11 b16 b17 b20
  · exact t756 h r0 r2 r12 r13 r14 r15 b9 b11 b16 b17 b20
theorem t753 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1132544 h b11 b14 b16 b20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1189888 h b11 b13 b17 b20)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t754 h r0 r2 r12 r13 r14 r15 b11 b16 b17 b20
  · exact t757 h r0 r12 r13 r14 r15 b2 b11 b16 b17 b20
theorem t752 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x67602 h b1 b4 b11 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  exact f1x147462 h b1 b2 b14 b17
theorem t751 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  exact f1x196656 h b4 b5 b16 b17
theorem t750 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1086610 h r1 r4 r7 r10 r12 r15 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  exact f1x221184 h b13 b14 b16 b17
theorem t749 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t750 h r0 r1 r4 r7 r12 r15 r20 b2 b11 b16 b17
  · exact t751 h r0 r1 r7 r12 r15 r20 b2 b4 b11 b16 b17
theorem t748 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198788 h b2 b7 b11 b16 b17)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t749 h r0 r1 r7 r12 r15 r20 b2 b11 b16 b17
  · exact t752 h r0 r7 r12 r15 r20 b1 b2 b11 b16 b17
theorem t747 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x68160 h b6 b9 b11 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1102341 h r0 r2 r9 r12 r14 r15 r20)
  exact f1x147648 h b6 b7 b14 b17
theorem t746 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x10880 h b7 b9 b11 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1094661 h r0 r2 r10 r12 r13 r15 r20)
  exact f1x198144 h b9 b10 b16 b17
theorem t745 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1102341 h r0 r2 r9 r12 r14 r15 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1086052 h r2 r5 r6 r9 r12 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x196656 h b4 b5 b16 b17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1086548 h r2 r4 r6 r10 r12 r15 r20)
  exact f1x19584 h b7 b10 b11 b14
theorem t744 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t745 h r0 r2 r6 r9 r12 r15 r20 b7 b11 b16 b17
  · exact t746 h r0 r2 r6 r12 r15 r20 b7 b9 b11 b16 b17
theorem t743 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t744 h r0 r2 r6 r12 r15 r20 b7 b11 b16 b17
  · exact t747 h r0 r2 r12 r15 r20 b6 b7 b11 b16 b17
end A5.App.FQuadSeven
