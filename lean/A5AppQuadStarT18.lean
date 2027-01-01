import A5AppQuadStarT17
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t974 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b18:B 4 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x573509 h r0 r2 r6 r14 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x180483 h r0 r1 r8 r14 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x50438 h r1 r2 r8 r10 r14 r15)
  exact f1x134208 h b6 b10 b11 b17
theorem t973 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x542981 h r0 r2 r8 r11 r14 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x541062 h r1 r2 r7 r8 r14 r19)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t974 h r0 r1 r2 r8 r14 r15 r19 b3 b4 b5 b7 b11 b18
  · exact t975 h r0 r1 r2 r8 r14 r19 b3 b4 b5 b7 b11 b15 b18
theorem t972 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t973 h r0 r1 r2 r8 r14 r19 b3 b4 b5 b18
  · exact t976 h r0 r1 r2 r8 r19 b3 b4 b5 b14 b18
theorem t971 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t972 h r0 r1 r2 r8 r19 b3 b4 b5 b18
  · exact t977 h r0 r1 r2 r19 b3 b4 b5 b8 b18
theorem t970 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x268805 h r0 r2 r9 r11 r12 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x70406 h r1 r2 r8 r9 r12 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x266886 h r1 r2 r7 r9 r12 r18)
  exact f1x19584 h b7 b10 b11 b14
theorem t969 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x328006 h r1 r2 r6 r8 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x70406 h r1 r2 r8 r9 r12 r16)
  exact f1x529472 h b6 b10 b12 b19
theorem t968 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x41734 h r1 r2 r8 r9 r13 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x180483 h r0 r1 r8 r14 r15 r17)
  exact f1x134208 h b6 b10 b11 b17
theorem t967 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x803331 h r0 r1 r9 r14 r18 r19)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t968 h r0 r1 r2 r8 r9 r14 r15 r18 b3 b4 b5 b10 b19
  · exact t969 h r0 r1 r2 r8 r9 r14 r18 b3 b4 b5 b10 b15 b19
theorem t966 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t967 h r0 r1 r2 r8 r9 r14 r18 b3 b4 b5 b10
  · exact t970 h r0 r1 r2 r8 r9 r18 b3 b4 b5 b10 b14
theorem t965 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x54277 h r0 r2 r10 r12 r14 r15)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x331845 h r0 r2 r6 r12 r16 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x83462 h r1 r2 r9 r10 r14 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x852997 h r0 r2 r10 r16 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329987 h r0 r1 r8 r11 r16 r18)
  exact f1x10880 h b7 b9 b11 b13
theorem t964 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r13:R 2 5) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x91141 h r0 r2 r10 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x205827 h r0 r1 r10 r13 r16 r17)
  exact f1x163880 h b3 b5 b15 b17
theorem t963 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x297475 h r0 r1 r9 r11 r15 r18)
  exact f1x6528 h b7 b8 b11 b12
end A5.App.FQuadStar
