import A5AppQuadStarT19
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t950 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r14:R 2 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x196656 h b4 b5 b16 b17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t951 h r0 r1 r2 r3 r10 r14 r16 r19 b4 b5 b9 b13 b17
  · exact t954 h r0 r1 r2 r3 r10 r14 r16 b4 b5 b9 b13 b17 b19
theorem t949 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r14:R 2 6) (r17:R 3 6) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x13056 h b8 b9 b12 b13)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x151689 h r0 r3 r7 r12 r14 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x54277 h r0 r2 r10 r12 r14 r15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x138249 h r0 r3 r10 r11 r12 r17)
  exact f1x10880 h b7 b9 b11 b13
theorem t948 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r10:R 1 6) (r14:R 2 6) (r17:R 3 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x151813 h r0 r2 r8 r12 r14 r17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x180483 h r0 r1 r8 r14 r15 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x134410 h r1 r3 r8 r10 r11 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x147850 h r1 r3 r7 r8 r14 r17)
  exact f1x10880 h b7 b9 b11 b13
theorem t947 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r14:R 2 6) (r17:R 3 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t948 h r0 r1 r2 r3 r8 r10 r14 r17 b4 b5 b9 b13
  · exact t949 h r0 r1 r2 r3 r10 r14 r17 b4 b5 b8 b9 b13
theorem t946 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t947 h r0 r1 r2 r3 r10 r14 r17 b4 b5 b9 b13
  · exact t950 h r0 r1 r2 r3 r10 r14 b4 b5 b9 b13 b17
theorem t945 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x272645 h r0 r2 r8 r11 r13 r18)
  exact f1x540992 h b6 b8 b14 b19
theorem t944 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x136268 h r2 r3 r6 r10 r12 r17)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272645 h r0 r2 r8 r11 r13 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t943 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x786480 h b4 b5 b18 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x287753 h r0 r3 r10 r13 r14 r18)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t944 h r0 r1 r2 r3 r6 r10 r13 r17 r18 b4 b5 b9 b14 b16 b19
  · exact t945 h r0 r1 r2 r3 r10 r13 r17 r18 b4 b5 b6 b9 b14 b16 b19
theorem t942 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x657667 h r0 r1 r8 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x138249 h r0 r3 r10 r11 r12 r17)
  exact f1x266816 h b6 b9 b12 b18
theorem t941 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x659525 h r0 r2 r6 r12 r17 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t940 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x795651 h r0 r1 r10 r13 r18 r19)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t941 h r0 r1 r2 r3 r6 r10 r13 r17 r19 b4 b5 b9 b16 b18
  · exact t942 h r0 r1 r2 r3 r10 r13 r17 r19 b4 b5 b6 b9 b16 b18
theorem t939 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t940 h r0 r1 r2 r3 r10 r13 r17 r19 b4 b5 b9 b16
  · exact t943 h r0 r1 r2 r3 r10 r13 r17 b4 b5 b9 b16 b19
end A5.App.FQuadStar
