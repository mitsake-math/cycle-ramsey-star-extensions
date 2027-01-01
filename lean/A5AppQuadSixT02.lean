import A5AppQuadSixT01
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t296 (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17076 h r2 r4 r5 r7 r9 r14)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x16649 h b0 b3 b8 b14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1940 h r2 r4 r7 r8 r9 r10)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x18442 h b1 b3 b11 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6324 h r2 r4 r5 r7 r11 r12)
  exact f1x21512 h b3 b10 b12 b14
theorem t295 (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 2 3 (by decide) with r9|b9
  · exact t296 h r2 r4 r5 r7 r9 b0 b1 b3
  · exact t297 h r2 r4 r5 r7 b0 b1 b3 b9
theorem t294 (r2:R 0 3) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x27 h b0 b1 b3 b4)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t295 h r2 r4 r5 r7 b0 b1 b3
  · exact t298 h r2 r4 r5 b0 b1 b3 b7
theorem t293 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b6:B 1 3) (b8:B 1 5) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x579 h b0 b1 b6 b9)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x10412 h r2 r3 r5 r7 r11 r13)
  exact f1x449 h b0 b6 b7 b8
theorem t292 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b8:B 1 5) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18540 h r2 r3 r5 r6 r11 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x16529 h b0 b4 b7 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10412 h r2 r3 r5 r7 r11 r13)
  exact f1x24848 h b4 b8 b13 b14
theorem t291 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b8:B 1 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2307 h b0 b1 b8 b11)
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t292 h r2 r3 r5 r6 r11 b0 b1 b4 b8
  · exact t293 h r2 r3 r5 r11 b0 b1 b4 b6 b8
theorem t290 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r8:R 1 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b9:B 2 3) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x579 h b0 b1 b6 b9)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x8722 h b1 b4 b9 b13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x9516 h r2 r3 r5 r8 r10 r13)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x1155 h b0 b1 b7 b10)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x10412 h r2 r3 r5 r7 r11 r13)
  exact f1x3586 h b1 b9 b10 b11
theorem t289 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17196 h r2 r3 r5 r8 r9 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x16529 h b0 b4 b7 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2956 h r2 r3 r7 r8 r9 r11)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x17426 h b1 b4 b10 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9516 h r2 r3 r5 r8 r10 r13)
  exact f1x26640 h b4 b11 b13 b14
theorem t288 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r8:R 1 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 2 3 (by decide) with r9|b9
  · exact t289 h r2 r3 r5 r8 r9 b0 b1 b4
  · exact t290 h r2 r3 r5 r8 b0 b1 b4 b9
theorem t287 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) : False:=by
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t288 h r2 r3 r5 r8 b0 b1 b4
  · exact t291 h r2 r3 r5 b0 b1 b4 b8
theorem t286 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b7:B 1 4) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1155 h b0 b1 b7 b10)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x449 h b0 b6 b7 b8)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17196 h r2 r3 r5 r8 r9 r14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5428 h r2 r4 r5 r8 r10 r12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9516 h r2 r3 r5 r8 r10 r13)
  exact f1x24768 h b6 b7 b13 b14
theorem t285 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b8:B 1 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2307 h b0 b1 b8 b11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6324 h r2 r4 r5 r7 r11 r12)
  exact f1x20800 h b6 b8 b12 b14
end A5.App.FQuadSix
