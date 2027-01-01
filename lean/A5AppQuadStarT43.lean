import A5AppQuadStarT42
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t674 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x19584 h b7 b10 b11 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x287009 h r0 r5 r8 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x549385 h r0 r3 r9 r13 r14 r19)
  exact f1x558208 h b7 b10 b15 b19
theorem t673 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x287753 h r0 r3 r10 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x795651 h r0 r1 r10 r13 r18 r19)
  exact f1x575488 h b11 b14 b15 b19
theorem t672 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t673 h r0 r1 r3 r5 r9 r10 r13 r18 b4 b7 b11 b15 b16
  · exact t674 h r0 r1 r3 r5 r9 r13 r18 b4 b7 b10 b11 b15 b16
theorem t671 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x794721 h r0 r5 r6 r13 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x279144 h r3 r5 r6 r9 r14 r18)
  exact f1x19584 h b7 b10 b11 b14
theorem t670 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x795651 h r0 r1 r10 r13 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x267810 h r1 r5 r9 r10 r12 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t669 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x426529 h r0 r5 r9 r15 r17 r18)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t670 h r0 r1 r5 r9 r10 r13 r15 r18 b4 b7 b11 b16 b17
  · exact t671 h r0 r1 r5 r9 r13 r15 r18 b4 b7 b10 b11 b16 b17
theorem t668 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t669 h r0 r1 r5 r9 r13 r15 r18 b4 b7 b11 b16
  · exact t672 h r0 r1 r5 r9 r13 r18 b4 b7 b11 b15 b16
theorem t667 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b14:B 2 6) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x147648 h b6 b7 b14 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x794721 h r0 r5 r6 r13 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x271464 h r3 r5 r6 r10 r13 r18)
  exact f1x558208 h b7 b10 b15 b19
theorem t666 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x287009 h r0 r5 r8 r13 r14 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x283169 h r0 r5 r9 r12 r14 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x549385 h r0 r3 r9 r13 r14 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t665 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t666 h r0 r5 r9 r11 r13 r14 r18 b2 b4 b7 b16 b17
  · exact t667 h r0 r5 r9 r11 r13 r18 b2 b4 b7 b14 b16 b17
theorem t664 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x272645 h r0 r2 r8 r11 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x268805 h r0 r2 r9 r11 r12 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x11812 h r2 r5 r9 r10 r11 r13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x796708 h r2 r5 r11 r13 r18 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t663 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x141857 h r0 r5 r9 r11 r13 r17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t664 h r0 r2 r5 r9 r11 r13 r18 b4 b7 b16 b17
  · exact t665 h r0 r5 r9 r11 r13 r18 b2 b4 b7 b16 b17
end A5.App.FQuadStar
