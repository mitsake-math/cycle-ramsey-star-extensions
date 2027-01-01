import A5AppQuadSevenT100
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t826 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t827 h r0 r1 r6 r13 r15 b11 b12 b14
  · exact t838 h r0 r1 r13 r15 b6 b11 b12 b14
theorem t825 (r0:R 0 1) (r13:R 2 5) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t826 h r0 r1 r13 r15 b11 b12 b14
  · exact t843 h r0 r13 r15 b1 b11 b12 b14
theorem t824 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x58024 h r3 r5 r7 r9 r13 r14 r15)
  exact f1x133154 h b1 b5 b11 b17
theorem t823 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x58520 h r3 r4 r7 r10 r13 r14 r15)
  exact f1x529472 h b6 b10 b12 b19
theorem t822 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t823 h r0 r3 r4 r7 r13 r14 r15 b1 b2 b6 b11 b12
  · exact t824 h r0 r3 r7 r13 r14 r15 b1 b2 b4 b6 b11 b12
theorem t821 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x581777 h r0 r4 r7 r13 r14 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x58520 h r3 r4 r7 r10 r13 r14 r15)
  exact f1x529472 h b6 b10 b12 b19
theorem t820 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x582149 h r0 r2 r9 r13 r14 r15 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t819 (r0:R 0 1) (r2:R 0 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t820 h r0 r2 r3 r7 r9 r13 r14 r15 b1 b6 b8 b11 b12
  · exact t821 h r0 r2 r3 r7 r13 r14 r15 b1 b6 b8 b9 b11 b12
theorem t818 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x582149 h r0 r2 r9 r13 r14 r15 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x58148 h r2 r5 r8 r9 r13 r14 r15)
  exact f1x528418 h b1 b5 b12 b19
theorem t817 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x188689 h r0 r4 r8 r13 r14 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x58644 h r2 r4 r8 r10 r13 r14 r15)
  exact f1x134208 h b6 b10 b11 b17
theorem t816 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t817 h r0 r2 r4 r8 r13 r14 r15 b1 b6 b11 b12
  · exact t818 h r0 r2 r8 r13 r14 r15 b1 b4 b6 b11 b12
theorem t815 (r0:R 0 1) (r2:R 0 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t816 h r0 r2 r8 r13 r14 r15 b1 b6 b11 b12
  · exact t819 h r0 r2 r13 r14 r15 b1 b6 b8 b11 b12
end A5.App.FQuadSeven
