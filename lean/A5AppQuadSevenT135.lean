import A5AppQuadSevenT134
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t418 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t419 h r0 r4 r10 r11 r12 r15 r20 b3 b8 b18 b19
  · exact t422 h r0 r4 r11 r12 r15 r20 b3 b8 b10 b18 b19
theorem t417 (r0:R 0 1) (r11:R 2 3) (r20:R 5 6) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x819464 h b3 b8 b15 b18 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x790792 h b3 b8 b12 b18 b19)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t418 h r0 r4 r11 r12 r15 r20 b3 b8 b18 b19
  · exact t425 h r0 r11 r12 r15 r20 b3 b4 b8 b18 b19
theorem t416 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b1:B 0 2) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x266258 h b1 b4 b12 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100049 h r0 r4 r8 r11 r14 r15 r20)
  exact f1x540682 h b1 b3 b14 b19
theorem t415 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b4:B 0 5) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t414 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1100049 h r0 r4 r8 r11 r14 r15 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1084690 h r1 r4 r8 r10 r11 r15 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x20520 h b3 b5 b12 b14)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t413 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (r20:R 5 6) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t414 h r0 r1 r4 r8 r11 r15 r20 b3 b12 b18 b19
  · exact t415 h r0 r1 r8 r11 r15 r20 b3 b4 b12 b18 b19
theorem t412 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r20:R 5 6) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x823304 h b3 b12 b15 b18 b19)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t413 h r0 r1 r8 r11 r15 r20 b3 b12 b18 b19
  · exact t416 h r0 r8 r11 r15 r20 b1 b3 b12 b18 b19
theorem t411 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x294932 h b2 b4 b15 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186065 h r0 r4 r8 r11 r12 r17 r20)
  exact f1x655372 h b2 b3 b17 b19
theorem t410 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b3:B 0 4) (b4:B 0 5) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  exact f1x786480 h b4 b5 b18 b19
theorem t409 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b3:B 0 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x1186065 h r0 r4 r8 r11 r12 r17 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1056020 h r2 r4 r8 r10 r11 r12 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x163880 h b3 b5 b15 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  exact f1x983040 h b16 b17 b18 b19
theorem t408 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b3:B 0 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t409 h r0 r2 r4 r8 r11 r12 r20 b3 b15 b18 b19
  · exact t410 h r0 r2 r8 r11 r12 r20 b3 b4 b15 b18 b19
theorem t407 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r20:R 5 6) (b3:B 0 4) (b15:B 3 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t408 h r0 r2 r8 r11 r12 r20 b3 b15 b18 b19
  · exact t411 h r0 r8 r11 r12 r20 b2 b3 b15 b18 b19
end A5.App.FQuadSeven
