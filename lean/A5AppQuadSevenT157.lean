import A5AppQuadSevenT156
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t154 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t155 h r0 r2 r10 r11 r12 r14 r18 b1 b3 b4 b5
  · exact t156 h r0 r2 r10 r11 r14 r18 b1 b3 b4 b5 b12
theorem t153 (r0:R 0 1) (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x314385 h r0 r4 r10 r11 r14 r15 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x281876 h r2 r4 r8 r10 r11 r14 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x330 h b1 b3 b6 b8)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  exact f1x163880 h b3 b5 b15 b17
theorem t152 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t153 h r0 r2 r4 r10 r11 r14 r18 b1 b3 b5
  · exact t154 h r0 r2 r10 r11 r14 r18 b1 b3 b4 b5
theorem t151 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1056802 h b1 b5 b13 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x404489 h r0 r3 r10 r11 r13 r17 r18)
  exact f1x196656 h b4 b5 b16 b17
theorem t150 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x314385 h r0 r4 r10 r11 r14 r15 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x281876 h r2 r4 r8 r10 r11 r14 r18)
  exact f1x99072 h b8 b9 b15 b16
theorem t149 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x347145 h r0 r3 r10 r11 r14 r16 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x282124 h r2 r3 r9 r10 r11 r14 r18)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t150 h r0 r2 r3 r4 r10 r11 r14 r18 b1 b5 b9 b16
  · exact t151 h r0 r2 r3 r10 r11 r14 r18 b1 b4 b5 b9 b16
theorem t148 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t149 h r0 r2 r3 r10 r11 r14 r18 b1 b5
  · exact t152 h r0 r2 r10 r11 r14 r18 b1 b3 b5
theorem t147 (r0:R 0 1) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t148 h r0 r2 r10 r11 r14 r18 b1 b5
  · exact t157 h r0 r2 r10 r11 r18 b1 b5 b14
theorem t146 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t147 h r0 r2 r10 r11 r18 b1 b5
  · exact t160 h r0 r10 r11 r18 b1 b2 b5
theorem t145 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b5:B 0 6) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x347145 h r0 r3 r10 r11 r14 r16 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t144 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x314385 h r0 r4 r10 r11 r14 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1179668 h b2 b4 b17 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x312838 h r1 r2 r9 r10 r14 r15 r18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x196656 h b4 b5 b16 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x347145 h r0 r3 r10 r11 r14 r16 r18)
  exact f1x1572888 h b3 b4 b19 b20
theorem t143 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1720352 h b5 b14 b17 b19 b20)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t144 h r0 r1 r10 r11 r14 r15 r18 b5 b17 b19 b20
  · exact t145 h r0 r1 r10 r11 r14 r18 b5 b15 b17 b19 b20
end A5.App.FQuadSeven
