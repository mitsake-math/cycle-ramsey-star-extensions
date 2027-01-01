import A5AppFiveStarT25
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t198 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x21513 h r0 r3 r10 r12 r14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x151564 h r2 r3 r12 r14 r17)
  exact f1x73734 h b1 b2 b13 b16
theorem t197 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x147587 h r0 r1 r7 r14 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x266755 h r0 r1 r9 r12 r18)
  exact f1x10880 h b7 b9 b11 b13
theorem t196 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x479232 h r12 r14 r16 r17 r18)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t197 h r0 r1 r12 r14 r17 r18 b11 b13 b15 b16
  · exact t198 h r0 r12 r14 r17 r18 b1 b11 b13 b15 b16
theorem t195 (r0:R 0 1) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t196 h r0 r12 r14 r17 r18 b11 b13 b15
  · exact t199 h r0 r12 r17 r18 b11 b13 b14 b15
theorem t194 (r0:R 0 1) (r12:R 2 4) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t195 h r0 r12 r17 r18 b11 b13 b15
  · exact t202 h r0 r12 r18 b11 b13 b15 b17
theorem t193 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x98328 h b3 b4 b15 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12561 h r0 r4 r8 r12 r13)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x25617 h r0 r4 r10 r13 r14)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x25121 h r0 r5 r9 r13 r14)
  exact f1x99072 h b8 b9 b15 b16
theorem t192 (r0:R 0 1) (r3:R 0 4) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x12809 h r0 r3 r9 r12 r13)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x21513 h r0 r3 r10 r12 r14)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270409 h r0 r3 r6 r13 r18)
  exact f1x787968 h b9 b10 b18 b19
theorem t191 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b19:B 4 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t192 h r0 r3 r12 r13 r14 b11 b15 b16 b19
  · exact t193 h r0 r12 r13 r14 b3 b11 b15 b16 b19
theorem t190 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b5:B 0 6) (b11:B 2 3) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x73797 h r0 r2 r6 r13 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x77836 h r2 r3 r12 r13 r16)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x73859 h r0 r1 r7 r13 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331782 h r1 r2 r12 r16 r18)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x163880 h b3 b5 b15 b17)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x213010 h r1 r4 r14 r16 r17)
  exact f1x786480 h b4 b5 b18 b19
theorem t189 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270409 h r0 r3 r6 r13 r18)
  exact f1x295552 h b7 b9 b15 b18
theorem t188 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x73859 h r0 r1 r7 r13 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331968 h r6 r7 r12 r16 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x91264 h r7 r10 r13 r14 r16)
  exact f1x787968 h b9 b10 b18 b19
theorem t187 (r0:R 0 1) (r5:R 0 6) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x20769 h r0 r5 r8 r12 r14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x25121 h r0 r5 r9 r13 r14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x90148 h r2 r5 r13 r14 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t188 h r0 r5 r6 r7 r12 r13 r14 r16 b2 b8 b9 b11 b15 b19
  · exact t189 h r0 r5 r6 r12 r13 r14 r16 b2 b7 b8 b9 b11 b15 b19
end A5.App.FFiveStar
