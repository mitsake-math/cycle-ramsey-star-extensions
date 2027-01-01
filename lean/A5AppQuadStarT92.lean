import A5AppQuadStarT91
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t86 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b11:B 2 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t87 h r2 r4 r5 r7 r10 r13 r19 b11 b16 b17
  · exact t88 h r4 r5 r7 r10 r13 r19 b2 b11 b16 b17
theorem t85 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b17:B 3 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x74914 h r1 r5 r7 r10 r13 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x590256 h r4 r5 r7 r8 r16 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x603264 h r7 r10 r12 r13 r16 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4355 h b0 b1 b8 b12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x852129 h r0 r5 r7 r16 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623633 h r0 r4 r10 r15 r16 r19)
  exact f1x34826 h b1 b3 b11 b15
theorem t84 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b17:B 3 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11440 h r4 r5 r7 r10 r11 r13)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t85 h r4 r5 r7 r10 r13 r16 r19 b11 b17
  · exact t86 h r4 r5 r7 r10 r13 r19 b11 b16 b17
theorem t83 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b17:B 3 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t84 h r4 r5 r7 r10 r13 r19 b17
  · exact t93 h r4 r7 r10 r13 r19 b5 b17
theorem t82 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t83 h r4 r7 r10 r13 r19 b17
  · exact t106 h r4 r10 r13 r19 b7 b17
theorem t81 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t82 h r4 r10 r13 r19 b17
  · exact t121 h r4 r10 r13 b17 b19
theorem t80 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b5:B 0 6) (b8:B 1 4) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x524577 h b0 b5 b8 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x142353 h r0 r4 r10 r11 r13 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x140372 h r2 r4 r6 r10 r13 r17)
  exact f1x540992 h b6 b8 b14 b19
theorem t79 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x35602 h r1 r4 r8 r9 r11 r15)
  exact f1x540682 h b1 b3 b14 b19
theorem t78 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67928 h r3 r4 r6 r8 r11 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x10648 h r3 r4 r7 r8 r11 r13)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x35416 h r3 r4 r6 r9 r11 r15)
  exact f1x66053 h b0 b2 b9 b16
theorem t77 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x142353 h r0 r4 r10 r11 r13 r17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x404736 h r8 r10 r11 r13 r17 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x557092 h b2 b5 b15 b19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t78 h r3 r4 r6 r8 r10 r11 r13 r15 r17 b0 b2 b5 b14 b18 b19
  · exact t79 h r4 r6 r8 r10 r11 r13 r15 r17 b0 b2 b3 b5 b14 b18 b19
theorem t76 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x106755 h r0 r1 r8 r13 r15 r16)
  exact f1x333824 h b11 b12 b16 b18
theorem t75 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x78085 h r0 r2 r8 r12 r13 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x45573 h r0 r2 r9 r12 r13 r15)
  exact f1x68160 h b6 b9 b11 b16
end A5.App.FQuadStar
