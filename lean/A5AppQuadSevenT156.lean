import A5AppQuadSevenT155
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t166 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (r20:R 5 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t167 h r0 r3 r10 r11 r13 r18 r20 b1 b2 b4 b5
  · exact t168 h r0 r3 r10 r11 r18 r20 b1 b2 b4 b5 b13
theorem t165 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t166 h r0 r3 r10 r11 r18 r20 b1 b2 b4 b5
  · exact t169 h r0 r3 r10 r11 r18 b1 b2 b4 b5 b20
theorem t164 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x404489 h r0 r3 r10 r11 r13 r17 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x36870 h b1 b2 b12 b15)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t163 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x314385 h r0 r4 r10 r11 r14 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x347145 h r0 r3 r10 r11 r14 r16 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x557092 h b2 b5 b15 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x805009 h r0 r4 r7 r11 r14 r18 r19)
  exact f1x229508 h b2 b7 b15 b16 b17
theorem t162 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t163 h r0 r3 r4 r10 r11 r14 r18 b1 b2 b5
  · exact t164 h r0 r3 r4 r10 r11 r18 b1 b2 b5 b14
theorem t161 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t162 h r0 r3 r4 r10 r11 r18 b1 b2 b5
  · exact t165 h r0 r3 r10 r11 r18 b1 b2 b4 b5
theorem t160 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t161 h r0 r3 r10 r11 r18 b1 b2 b5
  · exact t170 h r0 r10 r11 r18 b1 b2 b3 b5
theorem t159 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x797701 h r0 r2 r10 r11 r13 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x20520 h b3 b5 b12 b14)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1056802 h b1 b5 b13 b20)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t158 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317893 h r0 r2 r10 r11 r12 r18 r20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1056802 h b1 b5 b13 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x797701 h r0 r2 r10 r11 r13 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x404489 h r0 r3 r10 r11 r13 r17 r18)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t157 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) (b14:B 2 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t158 h r0 r2 r10 r11 r12 r18 b1 b5 b14
  · exact t159 h r0 r2 r10 r11 r18 b1 b5 b12 b14
theorem t156 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x797701 h r0 r2 r10 r11 r13 r18 r19)
  exact f1x528418 h b1 b5 b12 b19
theorem t155 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317893 h r0 r2 r10 r11 r12 r18 r20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1056802 h b1 b5 b13 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  exact f1x98328 h b3 b4 b15 b16
end A5.App.FQuadSeven
