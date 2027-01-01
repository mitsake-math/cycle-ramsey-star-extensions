import A5AppQuadSevenT137
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t382 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t383 h r0 r3 r8 r11 r13 r15 r20 b12 b18 b19
  · exact t384 h r0 r3 r8 r11 r15 r20 b12 b13 b18 b19
theorem t381 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t382 h r0 r3 r8 r11 r15 r20 b12 b18 b19
  · exact t385 h r0 r3 r11 r15 r20 b8 b12 b18 b19
theorem t380 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r20:R 5 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t381 h r0 r3 r11 r15 r20 b12 b18 b19
  · exact t390 h r0 r3 r11 r20 b12 b15 b18 b19
theorem t379 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b7:B 1 3) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186313 h r0 r3 r9 r11 r12 r17 r20)
  exact f1x655744 h b7 b8 b17 b19
theorem t378 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x99072 h b8 b9 b15 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1121289 h r0 r3 r10 r11 r12 r16 r20)
  exact f1x787968 h b9 b10 b18 b19
theorem t377 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186313 h r0 r3 r9 r11 r12 r17 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x786480 h b4 b5 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1055896 h r3 r4 r7 r10 r11 r12 r20)
  exact f1x165120 h b8 b10 b15 b17
theorem t376 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t377 h r0 r3 r7 r9 r11 r12 r20 b8 b15 b18 b19
  · exact t378 h r0 r3 r7 r11 r12 r20 b8 b9 b15 b18 b19
theorem t375 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b8:B 1 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t376 h r0 r3 r7 r11 r12 r20 b8 b15 b18 b19
  · exact t379 h r0 r3 r11 r12 r20 b7 b8 b15 b18 b19
theorem t374 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x787968 h b9 b10 b18 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1092617 h r0 r3 r10 r11 r13 r15 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1121289 h r0 r3 r10 r11 r12 r16 r20)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x270656 h b6 b8 b13 b18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1084504 h r3 r4 r6 r10 r11 r15 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t373 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100297 h r0 r3 r9 r11 r14 r15 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186313 h r0 r3 r9 r11 r12 r17 r20)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x540992 h b6 b8 b14 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1084008 h r3 r5 r6 r9 r11 r15 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x786480 h b4 b5 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1084504 h r3 r4 r6 r10 r11 r15 r20)
  exact f1x672800 h b5 b10 b14 b17 b19
theorem t372 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t373 h r0 r3 r9 r11 r12 r15 r20 b8 b18 b19
  · exact t374 h r0 r3 r11 r12 r15 r20 b8 b9 b18 b19
theorem t371 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t372 h r0 r3 r11 r12 r15 r20 b8 b18 b19
  · exact t375 h r0 r3 r11 r12 r20 b8 b15 b18 b19
end A5.App.FQuadSeven
