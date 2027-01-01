import A5AppFiveStarT26
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t186 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) (b19:B 4 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t187 h r0 r5 r12 r13 r14 r16 b11 b15 b19
  · exact t190 h r0 r12 r13 r14 r16 b5 b11 b15 b19
theorem t185 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (b11:B 2 3) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t186 h r0 r12 r13 r14 r16 b11 b15 b19
  · exact t191 h r0 r12 r13 r14 b11 b15 b16 b19
theorem t184 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x529411 h r0 r1 r10 r12 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x12809 h r0 r3 r9 r12 r13)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1584 h b4 b5 b9 b10)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x528481 h r0 r5 r6 r12 r19)
  exact f1x68160 h b6 b9 b11 b16
theorem t183 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x12809 h r0 r3 r9 r12 r13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x77836 h r2 r3 r12 r13 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270409 h r0 r3 r6 r13 r18)
  exact f1x294932 h b2 b4 b15 b18
theorem t182 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x73859 h r0 r1 r7 r13 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x529411 h r0 r1 r10 r12 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x134208 h b6 b10 b11 b17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x73797 h r0 r2 r6 r13 r16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x528481 h r0 r5 r6 r12 r19)
  exact f1x1188 h b2 b5 b7 b10
theorem t181 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x733184 h r12 r13 r16 r17 r19)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t182 h r0 r1 r12 r13 r16 r19 b4 b11 b15 b17
  · exact t183 h r0 r12 r13 r16 r19 b1 b4 b11 b15 b17
theorem t180 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t181 h r0 r12 r13 r16 r19 b4 b11 b15
  · exact t184 h r0 r12 r13 r19 b4 b11 b15 b16
theorem t179 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b5:B 0 6) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x529411 h r0 r1 r10 r12 r19)
  exact f1x34826 h b1 b3 b11 b15
theorem t178 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b5:B 0 6) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x12809 h r0 r3 r9 r12 r13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x540745 h r0 r3 r6 r14 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x4300 h r2 r3 r6 r7 r12)
  exact f1x295552 h b7 b9 b15 b18
theorem t177 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12561 h r0 r4 r8 r12 r13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x536624 h r4 r5 r12 r13 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266321 h r0 r4 r6 r12 r18)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t178 h r0 r3 r4 r6 r12 r13 r19 b5 b8 b11 b15 b18
  · exact t179 h r0 r4 r6 r12 r13 r19 b3 b5 b8 b11 b15 b18
theorem t176 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t177 h r0 r4 r12 r13 r19 b11 b15
  · exact t180 h r0 r12 r13 r19 b4 b11 b15
theorem t175 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t176 h r0 r12 r13 r19 b11 b15
  · exact t185 h r0 r12 r13 b11 b15 b19
end A5.App.FFiveStar
