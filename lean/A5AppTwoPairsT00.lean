import A5AppTwoPairsC01
namespace A5.App.FTwoPairs
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t38 (r0:R 0 1) (r6:R 1 3) (r9:R 2 3) (r12:R 3 4) (r13:R 3 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 1 2) (b9:B 2 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x549 h b0 b2 b5 b9)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1065 h b0 b3 b5 b10)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x1669 h r0 r2 r7 r9 r10)
  exact f1x170 h b1 b3 b5 b7
theorem t37 (r0:R 0 1) (r5:R 1 2) (r6:R 1 3) (r9:R 2 3) (r12:R 3 4) (r13:R 3 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 2 3) (b10:B 2 4) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x1155 h b0 b1 b7 b10)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x25248 h r5 r7 r9 r13 r14)
  exact f1x17426 h b1 b4 b10 b14
theorem t36 (r0:R 0 1) (r5:R 1 2) (r6:R 1 3) (r9:R 2 3) (r10:R 2 4) (r12:R 3 4) (r13:R 3 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 2 3) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x5157 h r0 r2 r5 r10 r12)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x13600 h r5 r8 r10 r12 r13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x25696 h r5 r6 r10 r13 r14)
  exact f1x16649 h b0 b3 b8 b14
theorem t35 (r0:R 0 1) (r5:R 1 2) (r6:R 1 3) (r9:R 2 3) (r12:R 3 4) (r13:R 3 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t36 h r0 r5 r6 r9 r10 r12 r13 b0 b1 b3 b4 b9
  · exact t37 h r0 r5 r6 r9 r12 r13 b0 b1 b3 b4 b9 b10
theorem t34 (r0:R 0 1) (r6:R 1 3) (r9:R 2 3) (r12:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b9:B 2 3) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x8722 h b1 b4 b9 b13)
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t35 h r0 r5 r6 r9 r12 r13 b0 b1 b3 b4 b9
  · exact t38 h r0 r6 r9 r12 r13 b0 b1 b3 b4 b5 b9
theorem t33 (r0:R 0 1) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (r12:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b9:B 2 3) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2641 h r0 r4 r6 r9 r11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x20561 h r0 r4 r6 r12 r14)
  exact f1x18442 h b1 b3 b11 b14
theorem t32 (r0:R 0 1) (r6:R 1 3) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b9:B 2 3) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4618 h b1 b3 b9 b12)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t33 h r0 r4 r6 r9 r12 b0 b1 b3 b9
  · exact t34 h r0 r6 r9 r12 b0 b1 b3 b4 b9
theorem t31 (r0:R 0 1) (r3:R 0 4) (r6:R 1 3) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 2 3) (b10:B 2 4) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x8722 h b1 b4 b9 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x24649 h r0 r3 r6 r13 r14)
  exact f1x17426 h b1 b4 b10 b14
theorem t30 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b9:B 2 3) (b10:B 2 4) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2641 h r0 r4 r6 r9 r11)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8408 h r3 r4 r6 r7 r13)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4440 h r3 r4 r6 r8 r12)
  exact f1x15360 h b10 b11 b12 b13
theorem t29 (r0:R 0 1) (r3:R 0 4) (r6:R 1 3) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b9:B 2 3) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1609 h r0 r3 r6 r9 r10)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x1155 h b0 b1 b7 b10)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t30 h r0 r3 r4 r6 r7 r9 b0 b1 b9 b10
  · exact t31 h r0 r3 r6 r7 r9 b0 b1 b4 b9 b10
theorem t28 (r0:R 0 1) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b9:B 2 3) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x579 h b0 b1 b6 b9)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t29 h r0 r3 r6 r9 b0 b1 b9
  · exact t32 h r0 r6 r9 b0 b1 b3 b9
theorem t27 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b0:B 0 1) (b2:B 0 3) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b9:B 2 3) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x549 h b0 b2 b5 b9)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4229 h b0 b2 b7 b12)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x4649 h r0 r3 r5 r9 r12)
  exact f1x204 h b2 b3 b6 b7
end A5.App.FTwoPairs
