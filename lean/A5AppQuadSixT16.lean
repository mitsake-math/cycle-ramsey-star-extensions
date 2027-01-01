import A5AppQuadSixT15
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t128 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r10:R 2 4) (r12:R 3 4) (b9:B 2 3) (b11:B 2 5) (b13:B 3 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x5428 h r2 r4 r5 r8 r10 r12)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x2880 h b6 b8 b9 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17524 h r2 r4 r5 r6 r10 r14)
  exact f1x26880 h b8 b11 b13 b14
theorem t127 (r0:R 0 1) (r4:R 0 5) (r5:R 1 2) (r10:R 2 4) (r12:R 3 4) (b9:B 2 3) (b11:B 2 5) (b13:B 3 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t128 h r0 r2 r4 r5 r10 r12 b9 b11 b13
  · exact t129 h r0 r4 r5 r10 r12 b2 b9 b11 b13
theorem t126 (r0:R 0 1) (r4:R 0 5) (r10:R 2 4) (r12:R 3 4) (b9:B 2 3) (b11:B 2 5) (b13:B 3 5) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t127 h r0 r4 r5 r10 r12 b9 b11 b13
  · exact t130 h r0 r4 r10 r12 b5 b9 b11 b13
theorem t125 (r0:R 0 1) (r10:R 2 4) (r12:R 3 4) (b9:B 2 3) (b11:B 2 5) (b13:B 3 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t126 h r0 r4 r10 r12 b9 b11 b13
  · exact t131 h r0 r10 r12 b4 b9 b11 b13
theorem t124 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (b2:B 0 3) (b9:B 2 3) (b13:B 3 5) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x8772 h b2 b6 b9 b13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x7249 h r0 r4 r6 r10 r11 r12)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x8722 h b1 b4 b9 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x22595 h r0 r1 r6 r11 r12 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x24588 h b2 b3 b13 b14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x6474 h r1 r3 r6 r8 r11 r12)
  exact f1x24848 h b4 b8 b13 b14
theorem t123 (r0:R 0 1) (r2:R 0 3) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (b9:B 2 3) (b13:B 3 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x7429 h r0 r2 r8 r10 r11 r12)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x8992 h b5 b8 b9 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x22565 h r0 r2 r5 r11 r12 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x24848 h b4 b8 b13 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x7249 h r0 r4 r6 r10 r11 r12)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x6324 h r2 r4 r5 r7 r11 r12)
  exact f1x24768 h b6 b7 b13 b14
theorem t122 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (b9:B 2 3) (b13:B 3 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t123 h r0 r2 r10 r11 r12 b9 b13
  · exact t124 h r0 r10 r11 r12 b2 b9 b13
theorem t121 (r0:R 0 1) (r10:R 2 4) (r12:R 3 4) (b9:B 2 3) (b13:B 3 5) : False:=by
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t122 h r0 r10 r11 r12 b9 b13
  · exact t125 h r0 r10 r12 b9 b11 b13
theorem t120 (r0:R 0 1) (r10:R 2 4) (b9:B 2 3) (b13:B 3 5) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t121 h r0 r10 r12 b9 b13
  · exact t132 h r0 r10 b9 b12 b13
theorem t119 (r0:R 0 1) (r5:R 1 2) (r10:R 2 4) (r13:R 3 5) (b1:B 0 2) (b2:B 0 3) (b9:B 2 3) (b11:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x2580 h b2 b4 b9 b11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x13361 h r0 r4 r5 r10 r12 r13)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4618 h b1 b3 b9 b12)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x9336 h r3 r4 r5 r6 r10 r13)
  exact f1x4676 h b2 b6 b9 b12
theorem t118 (r0:R 0 1) (r2:R 0 3) (r5:R 1 2) (r10:R 2 4) (r13:R 3 5) (b1:B 0 2) (b9:B 2 3) (b11:B 2 5) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x25637 h r0 r2 r5 r10 r13 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x18442 h b1 b3 b11 b14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x9516 h r2 r3 r5 r8 r10 r13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x2880 h b6 b8 b9 b11)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x9336 h r3 r4 r5 r6 r10 r13)
  exact f1x18704 h b4 b8 b11 b14
theorem t117 (r0:R 0 1) (r10:R 2 4) (r13:R 3 5) (b1:B 0 2) (b9:B 2 3) (b11:B 2 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x2594 h b1 b5 b9 b11)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t118 h r0 r2 r5 r10 r13 b1 b9 b11
  · exact t119 h r0 r5 r10 r13 b1 b2 b9 b11
end A5.App.FQuadSix
