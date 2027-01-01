import A5AppQuadSixT25
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t8 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) (b8:B 1 5) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x10512 h b4 b8 b11 b13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x18001 h r0 r4 r6 r9 r10 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x17106 h r1 r4 r6 r7 r9 r14)
  exact f1x3456 h b7 b8 b10 b11
theorem t7 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (r13:R 3 5) (r14:R 4 5) (b8:B 1 5) (b11:B 2 5) : False:=by
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x25129 h r0 r3 r5 r9 r13 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x25667 h r0 r1 r6 r10 r13 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x25219 h r0 r1 r7 r9 r13 r14)
  exact f1x3456 h b7 b8 b10 b11
theorem t6 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x19017 h r0 r3 r6 r9 r11 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x17226 h r1 r3 r6 r8 r9 r14)
  rcases h.co 3 5 (by decide) with r13|b13
  · exact t7 h r0 r1 r3 r6 r9 r13 r14 b8 b11
  · exact t8 h r0 r1 r3 r6 r9 r14 b8 b11 b13
theorem t5 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (r14:R 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t6 h r0 r1 r3 r6 r9 r14
  · exact t9 h r0 r1 r6 r9 r14 b3
theorem t4 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r14:R 4 5) : False:=by
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t5 h r0 r1 r6 r9 r14
  · exact t14 h r0 r1 r9 r14 b6
theorem t3 (r0:R 0 1) (r9:R 2 3) (r14:R 4 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t4 h r0 r1 r9 r14
  · exact t27 h r0 r9 r14 b1
theorem t2 (r0:R 0 1) (r9:R 2 3) : False:=by
  rcases h.co 4 5 (by decide) with r14|b14
  · exact t3 h r0 r9 r14
  · exact t48 h r0 r9 b14
theorem t1 (r0:R 0 1) : False:=by
  rcases h.co 2 3 (by decide) with r9|b9
  · exact t2 h r0 r9
  · exact t97 h r0 b9
theorem t0  : False:=by
  rcases h.co 0 1 (by decide) with r0|b0
  · exact t1 h r0
  · exact t168 h b0
end A5.App.FQuadSix
