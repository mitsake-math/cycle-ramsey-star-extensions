import A5AppQuadSevenT121
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t574 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  exact f1x1584 h b4 b5 b9 b10
theorem t573 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t574 h r0 r2 r7 r12 r14 r16 r17 r18 b11 b15
  · exact t575 h r0 r2 r7 r12 r14 r16 r17 b11 b15 b18
theorem t572 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t573 h r0 r2 r7 r12 r14 r16 r17 b11 b15
  · exact t580 h r0 r2 r12 r14 r16 r17 b7 b11 b15
theorem t571 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t572 h r0 r2 r12 r14 r16 r17 b11 b15
  · exact t587 h r0 r12 r14 r16 r17 b2 b11 b15
theorem t570 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t571 h r0 r12 r14 r16 r17 b11 b15
  · exact t598 h r0 r12 r14 r16 b11 b15 b17
theorem t569 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1102341 h r0 r2 r9 r12 r14 r15 r20)
  exact f1x1056802 h b1 b5 b13 b20
theorem t568 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1122 h b1 b5 b6 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1101969 h r0 r4 r7 r12 r14 r15 r20)
  exact f1x1057856 h b6 b10 b13 b20
theorem t567 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t568 h r0 r4 r12 r14 r15 r16 b1 b6 b11 b13
  · exact t569 h r0 r12 r14 r15 r16 b1 b4 b6 b11 b13
theorem t566 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x119825 h r0 r4 r10 r12 r14 r15 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t565 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b11:B 2 3) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  exact f1x1573632 h b8 b9 b19 b20
theorem t564 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b6:B 1 2) (b11:B 2 3) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t565 h r0 r5 r7 r12 r13 r14 r15 r16 b1 b2 b6 b11
  · exact t566 h r0 r7 r12 r13 r14 r15 r16 b1 b2 b5 b6 b11
theorem t563 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1122 h b1 b5 b6 b10)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x119329 h r0 r5 r9 r12 r14 r15 r16)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1984 h b6 b7 b8 b9 b10)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1093793 h r0 r5 r7 r12 r13 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  exact f1x1312000 h b8 b10 b18 b20
end A5.App.FQuadSeven
