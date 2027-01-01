import A5AppQuadSevenT136
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t394 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r20:R 5 6) (b1:B 0 2) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x36870 h b1 b2 b12 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1188172 h r2 r3 r6 r8 r13 r17 r20)
  exact f1x529472 h b6 b10 b12 b19
theorem t393 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r20:R 5 6) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1182474 h r1 r3 r8 r9 r11 r17 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  exact f1x295552 h b7 b9 b15 b18
theorem t392 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r20:R 5 6) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t393 h r0 r1 r3 r8 r11 r13 r17 r20 b12 b15 b18 b19
  · exact t394 h r0 r3 r8 r11 r13 r17 r20 b1 b12 b15 b18 b19
theorem t391 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r20:R 5 6) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t392 h r0 r3 r8 r11 r13 r17 r20 b12 b15 b18 b19
  · exact t395 h r0 r3 r8 r11 r13 r20 b12 b15 b17 b18 b19
theorem t390 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r20:R 5 6) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x823552 h b8 b12 b15 b18 b19)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t391 h r0 r3 r8 r11 r13 r20 b12 b15 b18 b19
  · exact t398 h r0 r3 r8 r11 r20 b12 b13 b15 b18 b19
theorem t389 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100297 h r0 r3 r9 r11 r14 r15 r20)
  exact f1x540992 h b6 b8 b14 b19
theorem t388 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x13056 h b8 b9 b12 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1092617 h r0 r3 r10 r11 r13 r15 r20)
  exact f1x787968 h b9 b10 b18 b19
theorem t387 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100297 h r0 r3 r9 r11 r14 r15 r20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1084008 h r3 r5 r6 r9 r11 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x786480 h b4 b5 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1084504 h r3 r4 r6 r10 r11 r15 r20)
  exact f1x21760 h b8 b10 b12 b14
theorem t386 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t387 h r0 r3 r6 r9 r11 r15 r20 b8 b12 b18 b19
  · exact t388 h r0 r3 r6 r11 r15 r20 b8 b9 b12 b18 b19
theorem t385 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t386 h r0 r3 r6 r11 r15 r20 b8 b12 b18 b19
  · exact t389 h r0 r3 r11 r15 r20 b6 b8 b12 b18 b19
theorem t384 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b12:B 2 4) (b13:B 2 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x811008 h b13 b14 b18 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x1100049 h r0 r4 r8 r11 r14 r15 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1100297 h r0 r3 r9 r11 r14 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t383 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r20:R 5 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1092617 h r0 r3 r10 r11 r13 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1220867 h r0 r1 r8 r13 r15 r17 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x786480 h b4 b5 b18 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100049 h r0 r4 r8 r11 r14 r15 r20)
  exact f1x672800 h b5 b10 b14 b17 b19
end A5.App.FQuadSeven
