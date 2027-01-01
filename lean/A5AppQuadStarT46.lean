import A5AppQuadStarT45
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t638 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t639 h r0 r1 r5 r9 r13 r15 r16 b4 b8 b12 b18
  · exact t642 h r0 r1 r5 r9 r13 r16 b4 b8 b12 b15 b18
theorem t637 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x540682 h b1 b3 b14 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x102915 h r0 r1 r9 r12 r15 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x540992 h b6 b8 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x204897 h r0 r5 r6 r13 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x74852 h r2 r5 r6 r10 r13 r16)
  exact f1x165120 h b8 b10 b15 b17
theorem t636 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x84513 h r0 r5 r9 r11 r14 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x156165 h r0 r2 r9 r13 r14 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t635 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t636 h r0 r5 r9 r12 r13 r14 r16 b3 b4 b8 b18 b19
  · exact t637 h r0 r5 r9 r12 r13 r16 b3 b4 b8 b14 b18 b19
theorem t634 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x13864 h r3 r5 r9 r10 r12 r13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x208936 h r3 r5 r12 r13 r16 r17)
  exact f1x655744 h b7 b8 b17 b19
theorem t633 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x537121 h r0 r5 r9 r12 r13 r19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t634 h r0 r3 r5 r9 r12 r13 r16 b4 b8 b18 b19
  · exact t635 h r0 r5 r9 r12 r13 r16 b3 b4 b8 b18 b19
theorem t632 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262417 h b0 b4 b8 b18)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t633 h r0 r5 r9 r12 r13 r16 b4 b8 b18
  · exact t638 h r0 r5 r9 r13 r16 b4 b8 b12 b18
theorem t631 (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x197416 h r3 r5 r8 r9 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x210176 h r8 r10 r12 r13 r16 r17)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x17411 h b0 b1 b10 b14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x168033 h r0 r5 r6 r12 r15 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x137505 h r0 r5 r8 r11 r12 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x537121 h r0 r5 r9 r12 r13 r19)
  exact f1x540682 h b1 b3 b14 b19
theorem t630 (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x25384 h r3 r5 r8 r9 r13 r14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x217856 h r8 r9 r12 r14 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x124160 h r8 r10 r13 r14 r15 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x132101 h b0 b2 b10 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x51489 h r0 r5 r8 r11 r14 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x537121 h r0 r5 r9 r12 r13 r19)
  exact f1x655372 h b2 b3 b17 b19
theorem t629 (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t630 h r5 r8 r9 r12 r13 r14 r15 r16 b1 b2 b4 b18
  · exact t631 h r5 r8 r9 r12 r13 r15 r16 b1 b2 b4 b14 b18
theorem t628 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x7460 h r2 r5 r8 r10 r11 r12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x74852 h r2 r5 r6 r10 r13 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x210176 h r8 r10 r12 r13 r16 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x2179 h b0 b1 b7 b11)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x20900 h r2 r5 r7 r8 r12 r14)
  exact f1x540682 h b1 b3 b14 b19
theorem t627 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x12940 h r2 r3 r7 r9 r12 r13)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11020 h r2 r3 r8 r9 r11 r13)
  exact f1x2179 h b0 b1 b7 b11
end A5.App.FQuadStar
