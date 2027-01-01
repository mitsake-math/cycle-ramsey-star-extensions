import A5AppQuadStarT90
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t98 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b17:B 3 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x163880 h b3 b5 b15 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x320640 h r7 r10 r13 r14 r15 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x582272 h r7 r9 r13 r14 r15 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262665 h b0 b3 b9 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x573571 h r0 r1 r7 r14 r15 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x549137 h r0 r4 r8 r13 r14 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x623633 h r0 r4 r10 r15 r16 r19)
  exact f1x327692 h b2 b3 b16 b18
theorem t97 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x527498 h r1 r3 r7 r10 r11 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x797824 h r7 r10 r11 r13 r18 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x6808 h r3 r4 r7 r9 r11 r12)
  exact f1x66053 h b0 b2 b9 b16
theorem t96 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b2:B 0 3) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x549385 h r0 r3 r9 r13 r14 r19)
  exact f1x68160 h b6 b9 b11 b16
theorem t95 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b2:B 0 3) (b5:B 0 6) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x591000 h r3 r4 r7 r10 r16 r19)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t96 h r0 r3 r4 r7 r10 r13 r14 r19 b2 b5 b6 b8 b16 b17
  · exact t97 h r3 r4 r7 r10 r13 r14 r19 b0 b2 b5 b6 b8 b16 b17
theorem t94 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b5:B 0 6) (b17:B 3 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x25748 h r2 r4 r7 r10 r13 r14)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t95 h r3 r4 r7 r10 r13 r14 r19 b2 b5 b17
  · exact t98 h r4 r7 r10 r13 r14 r19 b2 b3 b5 b17
theorem t93 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b5:B 0 6) (b17:B 3 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t94 h r4 r7 r10 r13 r14 r19 b5 b17
  · exact t99 h r4 r7 r10 r13 r19 b5 b14 b17
theorem t92 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x66053 h b0 b2 b9 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x533592 h r3 r4 r6 r10 r13 r19)
  exact f1x68160 h b6 b9 b11 b16
theorem t91 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x533282 h r1 r5 r8 r9 r13 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x534026 h r1 r3 r9 r10 r13 r19)
  exact f1x6156 h b2 b3 b11 b12
theorem t90 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x537121 h r0 r5 r9 r12 r13 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x529938 h r1 r4 r9 r10 r12 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x13864 h r3 r5 r9 r10 r12 r13)
  exact f1x34826 h b1 b3 b11 b15
theorem t89 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x557744 h r4 r5 r7 r9 r15 r19)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t90 h r4 r5 r7 r9 r10 r12 r13 r19 b2 b11 b15 b16 b17
  · exact t91 h r4 r5 r7 r9 r10 r13 r19 b2 b11 b12 b15 b16 b17
theorem t88 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t89 h r4 r5 r7 r9 r10 r13 r19 b2 b11 b16 b17
  · exact t92 h r4 r5 r7 r10 r13 r19 b2 b9 b11 b16 b17
theorem t87 (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25748 h r2 r4 r7 r10 r13 r14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x787604 h r2 r4 r7 r10 r18 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x333824 h b11 b12 b16 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12692 h r2 r4 r7 r8 r12 r13)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x529542 h r1 r2 r7 r10 r12 r19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x528612 h r2 r5 r6 r7 r12 r19)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x12940 h r2 r3 r7 r9 r12 r13)
  exact f1x68160 h b6 b9 b11 b16
end A5.App.FQuadStar
