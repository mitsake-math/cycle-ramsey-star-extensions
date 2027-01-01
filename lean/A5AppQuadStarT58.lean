import A5AppQuadStarT57
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t494 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b5:B 0 6) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x37460 h r2 r4 r6 r9 r12 r15)
  exact f1x73734 h b1 b2 b13 b16
theorem t493 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102481 h r0 r4 r6 r12 r15 r16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x168033 h r0 r5 r6 r12 r15 r17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t494 h r0 r3 r4 r6 r7 r12 r15 r17 b5 b8 b10 b14 b16 b19
  · exact t495 h r0 r3 r4 r6 r12 r15 r17 b5 b7 b8 b10 b14 b16 b19
theorem t492 (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (r17:R 3 6) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t493 h r0 r4 r6 r12 r15 r17 b8 b10 b14 b19
  · exact t496 h r4 r6 r12 r15 r17 b0 b8 b10 b14 b19
theorem t491 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b10:B 1 6) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x35416 h r3 r4 r6 r9 r11 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x164656 h r4 r5 r8 r9 r15 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x37460 h r2 r4 r6 r9 r12 r15)
  exact f1x528418 h b1 b5 b12 b19
theorem t490 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x43281 h r0 r4 r8 r11 r13 r15)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x41176 h r3 r4 r6 r7 r13 r15)
  exact f1x19584 h b7 b10 b11 b14
theorem t489 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x17411 h b0 b1 b10 b14)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t490 h r0 r3 r4 r6 r8 r13 r15 r17 b1 b10 b14 b19
  · exact t491 h r0 r3 r4 r6 r8 r15 r17 b1 b10 b13 b14 b19
theorem t488 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r15:R 3 4) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x35602 h r1 r4 r8 r9 r11 r15)
  exact f1x787968 h b9 b10 b18 b19
theorem t487 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r15:R 3 4) (r17:R 3 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295494 h r1 r2 r6 r9 r15 r18)
  exact f1x811008 h b13 b14 b18 b19
theorem t486 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r15:R 3 4) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x98642 h r1 r4 r6 r8 r15 r16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x164194 h r1 r5 r6 r8 r15 r17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t487 h r1 r2 r4 r6 r8 r15 r17 b5 b10 b14 b16 b19
  · exact t488 h r1 r4 r6 r8 r15 r17 b2 b5 b10 b14 b16 b19
theorem t485 (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r15:R 3 4) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t486 h r1 r4 r6 r8 r15 r17 b10 b14 b19
  · exact t489 h r4 r6 r8 r15 r17 b1 b10 b14 b19
theorem t484 (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t485 h r4 r6 r8 r15 r17 b10 b14 b19
  · exact t492 h r4 r6 r15 r17 b8 b10 b14 b19
theorem t483 (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t484 h r4 r6 r15 r17 b10 b14 b19
  · exact t497 h r4 r6 r17 b10 b14 b15 b19
end A5.App.FQuadStar
