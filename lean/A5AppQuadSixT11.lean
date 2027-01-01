import A5AppQuadSixT10
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t188 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (r11:R 2 5) (b0:B 0 1) (b5:B 1 2) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6474 h r1 r3 r6 r8 r11 r12)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x3404 h r2 r3 r6 r8 r10 r11)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t189 h r1 r2 r3 r6 r7 r8 r11 b0 b5 b10 b12
  · exact t190 h r1 r2 r3 r6 r8 r11 b0 b5 b7 b10 b12
theorem t187 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b5:B 1 2) : False:=by
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t188 h r1 r2 r3 r6 r8 r11 b0 b5
  · exact t191 h r1 r2 r3 r6 r8 b0 b5 b11
theorem t186 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (b0:B 0 1) (b4:B 0 5) (b11:B 2 5) (b14:B 4 5) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x26640 h b4 b11 b13 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x12586 h r1 r3 r5 r8 r12 r13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x9098 h r1 r3 r7 r8 r9 r13)
  exact f1x23040 h b9 b11 b12 b14
theorem t185 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (r11:R 2 5) (b0:B 0 1) (b4:B 0 5) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6474 h r1 r3 r6 r8 r11 r12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10442 h r1 r3 r6 r7 r11 r13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x3404 h r2 r3 r6 r8 r10 r11)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x2956 h r2 r3 r7 r8 r9 r11)
  exact f1x26112 h b9 b10 b13 b14
theorem t184 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b4:B 0 5) (b14:B 4 5) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x16529 h b0 b4 b7 b14)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t185 h r1 r2 r3 r5 r6 r7 r8 r11 b0 b4 b14
  · exact t186 h r1 r2 r3 r5 r6 r7 r8 b0 b4 b11 b14
theorem t183 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (b0:B 0 1) (b9:B 2 3) (b10:B 2 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x23040 h b9 b11 b12 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10442 h r1 r3 r6 r7 r11 r13)
  exact f1x26112 h b9 b10 b13 b14
theorem t182 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b10:B 2 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2956 h r2 r3 r7 r8 r9 r11)
  exact f1x15360 h b10 b11 b12 b13
theorem t181 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b10:B 2 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x21632 h b7 b10 b12 b14)
  rcases h.co 2 3 (by decide) with r9|b9
  · exact t182 h r1 r2 r3 r4 r5 r6 r7 r8 r9 b0 b10 b12 b14
  · exact t183 h r1 r2 r3 r4 r5 r6 r7 r8 b0 b9 b10 b12 b14
theorem t180 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b10:B 2 4) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x12586 h r1 r3 r5 r8 r12 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6474 h r1 r3 r6 r8 r11 r12)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x26112 h b9 b10 b13 b14
theorem t179 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b10:B 2 4) (b14:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t180 h r1 r2 r3 r4 r5 r6 r8 r12 b0 b10 b14
  · exact t181 h r1 r2 r3 r4 r5 r6 r8 b0 b10 b12 b14
theorem t178 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (r10:R 2 4) (b0:B 0 1) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5458 h r1 r4 r6 r8 r10 r12)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x3404 h r2 r3 r6 r8 r10 r11)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9516 h r2 r3 r5 r8 r10 r13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x1880 h r3 r4 r6 r8 r9 r10)
  exact f1x23040 h b9 b11 b12 b14
theorem t177 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b14:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t178 h r1 r2 r3 r4 r5 r6 r8 r10 b0 b14
  · exact t179 h r1 r2 r3 r4 r5 r6 r8 b0 b10 b14
end A5.App.FQuadSix
