import A5AppQuadSevenT168
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t10 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x854113 h r0 r5 r6 r11 r16 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  exact f1x1585152 h b12 b13 b19 b20
theorem t9 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t10 h r0 r3 r5 r6 r11 r16 r17 r18 b9 b13 b20
  · exact t11 h r0 r3 r5 r6 r11 r17 r18 b9 b13 b16 b20
theorem t8 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b9:B 1 5) (b20:B 5 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x404489 h r0 r3 r10 r11 r13 r17 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x401640 h r3 r5 r6 r7 r13 r17 r18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x99072 h b8 b9 b15 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x854113 h r0 r5 r6 r11 r16 r18 r19)
  exact f1x558208 h b7 b10 b15 b19
theorem t7 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x395880 h r3 r5 r6 r9 r11 r17 r18)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t8 h r0 r3 r5 r6 r11 r13 r17 r18 b9 b20
  · exact t9 h r0 r3 r5 r6 r11 r17 r18 b9 b13 b20
theorem t6 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t7 h r0 r3 r5 r6 r11 r17 r18
  · exact t12 h r0 r5 r6 r11 r17 r18 b3
theorem t5 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t6 h r0 r5 r6 r11 r17 r18
  · exact t31 h r0 r5 r6 r11 r18 b17
theorem t4 (r0:R 0 1) (r5:R 0 6) (r11:R 2 3) (r18:R 4 5) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t5 h r0 r5 r6 r11 r18
  · exact t54 h r0 r5 r11 r18 b6
theorem t3 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t4 h r0 r5 r11 r18
  · exact t119 h r0 r11 r18 b5
theorem t2 (r0:R 0 1) (r11:R 2 3) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t3 h r0 r11 r18
  · exact t242 h r0 r11 b18
theorem t1 (r0:R 0 1) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t2 h r0 r11
  · exact t459 h r0 b11
theorem t0  : False:=by
  rcases h.co 0 1 (by decide) with r0|b0
  · exact t1 h r0
  · exact t924 h b0
end A5.App.FQuadSeven
