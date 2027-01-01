import A5AppQuadSixT11
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t176 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b14:B 4 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t177 h r1 r2 r3 r4 r5 r6 r8 b0 b14
  · exact t184 h r1 r2 r3 r5 r6 r8 b0 b4 b14
theorem t175 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (r14:R 4 5) (b0:B 0 1) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x24682 h r1 r3 r5 r6 r13 r14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x20774 h r1 r2 r5 r8 r12 r14)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x17226 h r1 r3 r6 r8 r9 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x17734 h r1 r2 r6 r8 r10 r14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x18540 h r2 r3 r5 r6 r11 r14)
  exact f1x15360 h b10 b11 b12 b13
theorem t174 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 4 5 (by decide) with r14|b14
  · exact t175 h r1 r2 r3 r5 r6 r8 r14 b0
  · exact t176 h r1 r2 r3 r5 r6 r8 b0 b14
theorem t173 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t174 h r1 r2 r3 r5 r6 r8 b0
  · exact t187 h r1 r2 r3 r6 r8 b0 b5
theorem t172 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t173 h r1 r2 r3 r6 r8 b0
  · exact t194 h r1 r3 r6 r8 b0 b2
theorem t171 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (b0:B 0 1) : False:=by
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t172 h r1 r3 r6 r8 b0
  · exact t205 h r1 r3 r6 b0 b8
theorem t170 (r1:R 0 2) (r6:R 1 3) (b0:B 0 1) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t171 h r1 r3 r6 b0
  · exact t220 h r1 r6 b0 b3
theorem t169 (r1:R 0 2) (b0:B 0 1) : False:=by
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t170 h r1 r6 b0
  · exact t241 h r1 b0 b6
theorem t168 (b0:B 0 1) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t169 h r1 b0
  · exact t270 h b0 b1
theorem t167 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r13:R 3 5) (r14:R 4 5) (b2:B 0 3) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) (b12:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1548 h b2 b3 b9 b10)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x24682 h r1 r3 r5 r6 r13 r14)
  exact f1x4676 h b2 b6 b9 b12
theorem t166 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 1 2) (r13:R 3 5) (r14:R 4 5) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) (b12:B 3 4) : False:=by
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x24742 h r1 r2 r5 r7 r13 r14)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x1728 h b6 b7 b9 b10)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x24682 h r1 r3 r5 r6 r13 r14)
  exact f1x5256 h b3 b7 b10 b12
theorem t165 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) (b12:B 3 4) : False:=by
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x23040 h b9 b11 b12 b14)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x15360 h b10 b11 b12 b13)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t166 h r0 r1 r2 r5 r13 r14 b9 b10 b11 b12
  · exact t167 h r0 r1 r5 r13 r14 b2 b9 b10 b11 b12
end A5.App.FQuadSix
