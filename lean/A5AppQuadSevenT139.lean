import A5AppQuadSevenT138
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t370 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x983040 h b16 b17 b18 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1186065 h r0 r4 r8 r11 r12 r17 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1186313 h r0 r3 r9 r11 r12 r17 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t369 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r20:R 5 6) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1121289 h r0 r3 r10 r11 r12 r16 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1134853 h r0 r2 r8 r12 r14 r16 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x786480 h b4 b5 b18 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186065 h r0 r4 r8 r11 r12 r17 r20)
  exact f1x672800 h b5 b10 b14 b17 b19
theorem t368 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t369 h r0 r3 r8 r11 r12 r16 r20 b15 b18 b19
  · exact t370 h r0 r3 r8 r11 r12 r20 b15 b16 b18 b19
theorem t367 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b4:B 0 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x786480 h b4 b5 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x811008 h b13 b14 b18 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1100297 h r0 r3 r9 r11 r14 r15 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t366 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186065 h r0 r4 r8 r11 r12 r17 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100049 h r0 r4 r8 r11 r14 r15 r20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x811008 h b13 b14 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1092617 h r0 r3 r10 r11 r13 r15 r20)
  exact f1x672800 h b5 b10 b14 b17 b19
theorem t365 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t366 h r0 r3 r4 r8 r11 r12 r15 r20 b18 b19
  · exact t367 h r0 r3 r8 r11 r12 r15 r20 b4 b18 b19
theorem t364 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t365 h r0 r3 r8 r11 r12 r15 r20 b18 b19
  · exact t368 h r0 r3 r8 r11 r12 r20 b15 b18 b19
theorem t363 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t364 h r0 r3 r8 r11 r12 r20 b18 b19
  · exact t371 h r0 r3 r11 r12 r20 b8 b18 b19
theorem t362 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r20:R 5 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t363 h r0 r3 r11 r12 r20 b18 b19
  · exact t380 h r0 r3 r11 r20 b12 b18 b19
theorem t361 (r0:R 0 1) (r11:R 2 3) (r20:R 5 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t362 h r0 r3 r11 r20 b18 b19
  · exact t401 h r0 r11 r20 b3 b18 b19
theorem t360 (r0:R 0 1) (r11:R 2 3) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t361 h r0 r11 r20 b18 b19
  · exact t428 h r0 r11 b18 b19 b20
theorem t359 (r0:R 0 1) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b4:B 0 5) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1640707 h r0 r1 r8 r11 r16 r19 r20)
  exact f1x13056 h b8 b9 b12 b13
end A5.App.FQuadSeven
