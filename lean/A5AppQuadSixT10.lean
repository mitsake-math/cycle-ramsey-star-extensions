import A5AppQuadSixT09
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t200 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b2:B 0 3) (b9:B 2 3) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x20594 h r1 r4 r5 r6 r12 r14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x12586 h r1 r3 r5 r8 r12 r13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x5458 h r1 r4 r6 r8 r10 r12)
  exact f1x26112 h b9 b10 b13 b14
theorem t199 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b2:B 0 3) (b9:B 2 3) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x549 h b0 b2 b5 b9)
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t200 h r1 r3 r4 r5 r6 r8 r12 b0 b2 b9
  · exact t201 h r1 r3 r4 r5 r6 r8 b0 b2 b9 b12
theorem t198 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b2:B 0 3) (b7:B 1 4) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4229 h b0 b2 b7 b12)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6474 h r1 r3 r6 r8 r11 r12)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x18592 h b5 b7 b11 b14
theorem t197 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b2:B 0 3) (b10:B 2 4) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5010 h r1 r4 r7 r8 r9 r12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2776 h r3 r4 r6 r7 r9 r11)
  exact f1x15360 h b10 b11 b12 b13
theorem t196 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b2:B 0 3) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17226 h r1 r3 r6 r8 r9 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1880 h r3 r4 r6 r8 r9 r10)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t197 h r1 r3 r4 r6 r7 r8 r9 b0 b2 b10 b14
  · exact t198 h r1 r3 r4 r6 r8 r9 b0 b2 b7 b10 b14
theorem t195 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b2:B 0 3) : False:=by
  rcases h.co 2 3 (by decide) with r9|b9
  · exact t196 h r1 r3 r4 r6 r8 r9 b0 b2
  · exact t199 h r1 r3 r4 r6 r8 b0 b2 b9
theorem t194 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b2:B 0 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t195 h r1 r3 r4 r6 r8 b0 b2
  · exact t202 h r1 r3 r6 r8 b0 b2 b4
theorem t193 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b5:B 1 2) (b10:B 2 4) (b11:B 2 5) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x3616 h b5 b9 b10 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17226 h r1 r3 r6 r8 r9 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x18592 h b5 b7 b11 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5010 h r1 r4 r7 r8 r9 r12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9098 h r1 r3 r7 r8 r9 r13)
  exact f1x15360 h b10 b11 b12 b13
theorem t192 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r8:R 1 5) (r10:R 2 4) (b0:B 0 1) (b5:B 1 2) (b11:B 2 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5458 h r1 r4 r6 r8 r10 r12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17734 h r1 r2 r6 r8 r10 r14)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x1880 h r3 r4 r6 r8 r9 r10)
  exact f1x23040 h b9 b11 b12 b14
theorem t191 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b5:B 1 2) (b11:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x2097 h b0 b4 b5 b11)
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t192 h r1 r2 r3 r4 r6 r8 r10 b0 b5 b11
  · exact t193 h r1 r2 r3 r4 r6 r8 b0 b5 b10 b11
theorem t190 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (r11:R 2 5) (b0:B 0 1) (b5:B 1 2) (b7:B 1 4) (b10:B 2 4) (b12:B 3 4) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x4768 h b5 b7 b9 b12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17226 h r1 r3 r6 r8 r9 r14)
  exact f1x21632 h b7 b10 b12 b14
theorem t189 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (r11:R 2 5) (b0:B 0 1) (b5:B 1 2) (b10:B 2 4) (b12:B 3 4) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10442 h r1 r3 r6 r7 r11 r13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18630 h r1 r2 r6 r7 r11 r14)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x2956 h r2 r3 r7 r8 r9 r11)
  exact f1x26112 h b9 b10 b13 b14
end A5.App.FQuadSix
