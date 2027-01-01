import A5AppQuadStarT50
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t578 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t579 h r0 r5 r9 r13 r16 r17 r18 b4 b14
  · exact t580 h r0 r5 r9 r13 r16 r18 b4 b14 b17
theorem t577 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x84513 h r0 r5 r9 r11 r14 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x287009 h r0 r5 r8 r13 r14 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x283169 h r0 r5 r9 r12 r14 r18)
  exact f1x6528 h b7 b8 b11 b12
theorem t576 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t577 h r0 r5 r9 r13 r14 r16 r18 b4
  · exact t578 h r0 r5 r9 r13 r16 r18 b4 b14
theorem t575 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t576 h r0 r5 r9 r13 r16 r18 b4
  · exact t589 h r5 r9 r13 r16 r18 b0 b4
theorem t574 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t575 h r5 r9 r13 r16 r18 b4
  · exact t616 h r5 r9 r13 r16 b4 b18
theorem t573 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (b4:B 0 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t574 h r5 r9 r13 r16 b4
  · exact t645 h r5 r9 r13 b4 b16
theorem t572 (r5:R 0 6) (r9:R 1 5) (b4:B 0 5) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t573 h r5 r9 r13 b4
  · exact t688 h r5 r9 b4 b13
theorem t571 (r5:R 0 6) (b4:B 0 5) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t572 h r5 r9 b4
  · exact t767 h r5 b4 b9
theorem t570 (b4:B 0 5) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t571 h r5 b4
  · exact t898 h b4 b5
theorem t569 (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x725010 h r1 r4 r12 r16 r17 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x596016 h r4 r5 r11 r12 r16 r19)
  exact f1x1122 h b1 b5 b6 b10
theorem t568 (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x667668 h r2 r4 r12 r13 r17 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x665624 h r3 r4 r11 r13 r17 r19)
  exact f1x396 h b2 b3 b7 b8
theorem t567 (r4:R 0 5) (r11:R 2 3) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540992 h b6 b8 b14 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t568 h r4 r11 r12 r13 r17 r19 b6 b7 b8 b10 b14
  · exact t569 h r4 r11 r12 r17 r19 b6 b7 b8 b10 b13 b14
end A5.App.FQuadStar
