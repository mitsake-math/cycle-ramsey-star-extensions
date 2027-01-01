import A5AppQuadSevenT135
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t406 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x786480 h b4 b5 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  exact f1x336400 h b4 b9 b13 b16 b18
theorem t405 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186065 h r0 r4 r8 r11 r12 r17 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100049 h r0 r4 r8 r11 r14 r15 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x540682 h b1 b3 b14 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x787968 h b9 b10 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1084194 h r1 r5 r8 r9 r11 r15 r20)
  exact f1x672800 h b5 b10 b14 b17 b19
theorem t404 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t405 h r0 r4 r8 r11 r12 r15 r20 b3 b18 b19
  · exact t406 h r0 r8 r11 r12 r15 r20 b3 b4 b18 b19
theorem t403 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t404 h r0 r8 r11 r12 r15 r20 b3 b18 b19
  · exact t407 h r0 r8 r11 r12 r20 b3 b15 b18 b19
theorem t402 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r20:R 5 6) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t403 h r0 r8 r11 r12 r20 b3 b18 b19
  · exact t412 h r0 r8 r11 r20 b3 b12 b18 b19
theorem t401 (r0:R 0 1) (r11:R 2 3) (r20:R 5 6) (b3:B 0 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t402 h r0 r8 r11 r20 b3 b18 b19
  · exact t417 h r0 r11 r20 b3 b8 b18 b19
theorem t400 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r20:R 5 6) (b1:B 0 2) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x36870 h b1 b2 b12 b15)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1130828 h r2 r3 r6 r8 r14 r16 r20)
  exact f1x266816 h b6 b9 b12 b18
theorem t399 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r20:R 5 6) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  exact f1x558208 h b7 b10 b15 b19
theorem t398 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r20:R 5 6) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x110592 h b12 b13 b15 b16)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x811008 h b13 b14 b18 b19)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t399 h r0 r1 r3 r8 r11 r14 r16 r20 b12 b13 b15 b18 b19
  · exact t400 h r0 r3 r8 r11 r14 r16 r20 b1 b12 b13 b15 b18 b19
theorem t397 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r20:R 5 6) (b2:B 0 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1117450 h r1 r3 r8 r10 r11 r16 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  exact f1x558208 h b7 b10 b15 b19
theorem t396 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r20:R 5 6) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1060108 h r2 r3 r8 r10 r11 r13 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1067788 h r2 r3 r8 r9 r11 r14 r20)
  exact f1x787968 h b9 b10 b18 b19
theorem t395 (r0:R 0 1) (r3:R 0 4) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r20:R 5 6) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x184320 h b12 b14 b15 b17)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x983040 h b16 b17 b18 b19)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t396 h r0 r2 r3 r8 r11 r13 r14 r16 r20 b12 b15 b17 b18 b19
  · exact t397 h r0 r3 r8 r11 r13 r14 r16 r20 b2 b12 b15 b17 b18 b19
end A5.App.FQuadSeven
