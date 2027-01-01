import A5AppQuadStarT86
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t146 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b13:B 2 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t147 h r4 r10 r11 r14 r16 b13
  · exact t162 h r4 r10 r11 r16 b13 b14
theorem t145 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b13:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t146 h r4 r10 r11 r16 b13
  · exact t193 h r4 r10 r11 b13 b16
theorem t144 (r4:R 0 5) (r10:R 1 6) (b13:B 2 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t145 h r4 r10 r11 b13
  · exact t228 h r4 r10 b11 b13
theorem t143 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b5:B 0 6) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x147648 h b6 b7 b14 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x74060 h r2 r3 r6 r8 r13 r16)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x575488 h b11 b14 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272645 h r0 r2 r8 r11 r13 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t142 (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x13616 h r4 r5 r8 r10 r12 r13)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x37056 h b6 b7 b12 b15)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x661504 h b11 b12 b17 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x68720 h r4 r5 r6 r10 r11 r16)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x184320 h b12 b14 b15 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x278896 h r4 r5 r6 r8 r14 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t141 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (b7:B 1 3) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x655744 h b7 b8 b17 b19)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t142 h r4 r5 r8 r10 r13 b7 b15 b17 b19
  · exact t143 h r4 r8 r10 r13 b5 b7 b15 b17 b19
theorem t140 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (b2:B 0 3) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x557092 h b2 b5 b15 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11440 h r4 r5 r7 r10 r11 r13)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25880 h r3 r4 r8 r10 r13 r14)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x33029 h b0 b2 b8 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x287753 h r0 r3 r10 r13 r14 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t139 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25748 h r2 r4 r7 r10 r13 r14)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x575488 h b11 b14 b15 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x11440 h r4 r5 r7 r10 r11 r13)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x10648 h r3 r4 r7 r8 r11 r13)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x524577 h b0 b5 b8 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x540992 h b6 b8 b14 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x184320 h b12 b14 b15 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x77961 h r0 r3 r7 r12 r13 r16)
  exact f1x983040 h b16 b17 b18 b19
theorem t138 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t139 h r2 r4 r7 r10 r13 b15 b17 b19
  · exact t140 h r4 r7 r10 r13 b2 b15 b17 b19
theorem t137 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t138 h r4 r7 r10 r13 b15 b17 b19
  · exact t141 h r4 r10 r13 b7 b15 b17 b19
theorem t136 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b5:B 0 6) (b7:B 1 3) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x655744 h b7 b8 b17 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x43281 h r0 r4 r8 r11 r13 r15)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x106755 h r0 r1 r8 r13 r15 r16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x661504 h b11 b12 b17 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x983040 h b16 b17 b18 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x283665 h r0 r4 r10 r12 r14 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x303173 h r0 r2 r6 r13 r15 r18)
  exact f1x147648 h b6 b7 b14 b17
theorem t135 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b3:B 0 4) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25748 h r2 r4 r7 r10 r13 r14)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x540682 h b1 b3 b14 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12692 h r2 r4 r7 r8 r12 r13)
  exact f1x524577 h b0 b5 b8 b19
end A5.App.FQuadStar
