import A5AppQuadSixT04
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t260 (r1:R 0 2) (r4:R 0 5) (r7:R 1 4) (b0:B 0 1) (b6:B 1 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x12864 h b6 b9 b12 b13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x12356 h b2 b6 b12 b13)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t261 h r1 r2 r3 r4 r7 r8 r9 b0 b6 b12 b13
  · exact t262 h r1 r2 r3 r4 r7 r9 b0 b6 b8 b12 b13
theorem t259 (r1:R 0 2) (r4:R 0 5) (r7:R 1 4) (r12:R 3 4) (b0:B 0 1) (b6:B 1 3) (b8:B 1 5) (b13:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x8453 h b0 b2 b8 b13)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x353 h b0 b5 b6 b8)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6324 h r2 r4 r5 r7 r11 r12)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x2880 h b6 b8 b9 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17076 h r2 r4 r5 r7 r9 r14)
  exact f1x26880 h b8 b11 b13 b14
theorem t258 (r1:R 0 2) (r4:R 0 5) (r7:R 1 4) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b6:B 1 3) (b13:B 3 5) : False:=by
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x5010 h r1 r4 r7 r8 r9 r12)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x8772 h b2 b6 b9 b13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6534 h r1 r2 r7 r8 r11 r12)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x10336 h b5 b6 b11 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x20774 h r1 r2 r5 r8 r12 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x5428 h r2 r4 r5 r8 r10 r12)
  exact f1x26112 h b9 b10 b13 b14
theorem t257 (r1:R 0 2) (r4:R 0 5) (r7:R 1 4) (r12:R 3 4) (b0:B 0 1) (b6:B 1 3) (b13:B 3 5) : False:=by
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t258 h r1 r4 r7 r8 r12 b0 b6 b13
  · exact t259 h r1 r4 r7 r12 b0 b6 b8 b13
theorem t256 (r1:R 0 2) (r7:R 1 4) (b0:B 0 1) (b6:B 1 3) (b13:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t257 h r1 r4 r7 r12 b0 b6 b13
  · exact t260 h r1 r4 r7 b0 b6 b12 b13
theorem t255 (r1:R 0 2) (r7:R 1 4) (r8:R 1 5) (r13:R 3 5) (b0:B 0 1) (b2:B 0 3) (b5:B 1 2) (b6:B 1 3) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x549 h b0 b2 b5 b9)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1065 h b0 b3 b5 b10)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x5010 h r1 r4 r7 r8 r9 r12)
  exact f1x29 h b0 b2 b3 b4
theorem t254 (r1:R 0 2) (r2:R 0 3) (r7:R 1 4) (r8:R 1 5) (r13:R 3 5) (b0:B 0 1) (b5:B 1 2) (b6:B 1 3) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x9606 h r1 r2 r7 r8 r10 r13)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1065 h b0 b3 b5 b10)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x5216 h b5 b6 b10 b12)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6534 h r1 r2 r7 r8 r11 r12)
  exact f1x3616 h b5 b9 b10 b11
theorem t253 (r1:R 0 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b5:B 1 2) (b6:B 1 3) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x353 h b0 b5 b6 b8)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t254 h r1 r2 r7 r8 r13 b0 b5 b6
  · exact t255 h r1 r7 r8 r13 b0 b2 b5 b6
theorem t252 (r1:R 0 2) (r5:R 1 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 3) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x340 h b2 b4 b6 b8)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x29 h b0 b2 b3 b4)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x12586 h r1 r3 r5 r8 r12 r13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x9098 h r1 r3 r7 r8 r9 r13)
  exact f1x4676 h b2 b6 b9 b12
theorem t251 (r1:R 0 2) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b2:B 0 3) (b6:B 1 3) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x12466 h r1 r4 r5 r7 r12 r13)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x8888 h r3 r4 r5 r7 r9 r13)
  exact f1x4676 h b2 b6 b9 b12
theorem t250 (r1:R 0 2) (r5:R 1 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b2:B 0 3) (b6:B 1 3) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t251 h r1 r4 r5 r7 r13 b0 b2 b6
  · exact t252 h r1 r5 r7 r13 b0 b2 b4 b6
theorem t249 (r1:R 0 2) (r2:R 0 3) (r5:R 1 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b6:B 1 3) (b8:B 1 5) (b14:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x16649 h b0 b3 b8 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x10412 h r2 r3 r5 r7 r11 r13)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x2880 h b6 b8 b9 b11)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x8888 h r3 r4 r5 r7 r9 r13)
  exact f1x18704 h b4 b8 b11 b14
end A5.App.FQuadSix
