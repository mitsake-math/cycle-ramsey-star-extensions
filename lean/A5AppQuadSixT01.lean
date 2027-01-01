import A5AppQuadSixT00
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t308 (r2:R 0 3) (r7:R 1 4) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) (b11:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x2097 h b0 b4 b5 b11)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x3106 h b1 b5 b10 b11)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x1940 h r2 r4 r7 r8 r9 r10)
  exact f1x2594 h b1 b5 b9 b11
theorem t307 (r2:R 0 3) (r7:R 1 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 1 2) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1065 h b0 b3 b5 b10)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x27 h b0 b1 b3 b4)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x3284 h r2 r4 r6 r7 r10 r11)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x579 h b0 b1 b6 b9)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x1940 h r2 r4 r7 r8 r9 r10)
  exact f1x353 h b0 b5 b6 b8
theorem t306 (r2:R 0 3) (r3:R 0 4) (r7:R 1 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) (b8:B 1 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x306 h b1 b4 b5 b8)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x353 h b0 b5 b6 b8)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x3284 h r2 r4 r6 r7 r10 r11)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x2776 h r3 r4 r6 r7 r9 r11)
  exact f1x1570 h b1 b5 b9 b10
theorem t305 (r2:R 0 3) (r3:R 0 4) (r7:R 1 4) (r8:R 1 5) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) : False:=by
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x2956 h r2 r3 r7 r8 r9 r11)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x579 h b0 b1 b6 b9)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x3404 h r2 r3 r6 r8 r10 r11)
  exact f1x1570 h b1 b5 b9 b10
theorem t304 (r2:R 0 3) (r3:R 0 4) (r7:R 1 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) : False:=by
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t305 h r2 r3 r7 r8 r11 b0 b1 b5
  · exact t306 h r2 r3 r7 r11 b0 b1 b5 b8
theorem t303 (r2:R 0 3) (r7:R 1 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t304 h r2 r3 r7 r11 b0 b1 b5
  · exact t307 h r2 r7 r11 b0 b1 b3 b5
theorem t302 (r2:R 0 3) (r7:R 1 4) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) : False:=by
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t303 h r2 r7 r11 b0 b1 b5
  · exact t308 h r2 r7 b0 b1 b5 b11
theorem t301 (r2:R 0 3) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) : False:=by
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t302 h r2 r7 b0 b1 b5
  · exact t309 h r2 b0 b1 b5 b7
theorem t300 (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b6:B 1 3) (b7:B 1 4) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x579 h b0 b1 b6 b9)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x5428 h r2 r4 r5 r8 r10 r12)
  exact f1x449 h b0 b6 b7 b8
theorem t299 (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 4) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17524 h r2 r4 r5 r6 r10 r14)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x16649 h b0 b3 b8 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5428 h r2 r4 r5 r8 r10 r12)
  exact f1x20616 h b3 b7 b12 b14
theorem t298 (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b7:B 1 4) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1155 h b0 b1 b7 b10)
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t299 h r2 r4 r5 r6 r10 b0 b1 b3 b7
  · exact t300 h r2 r4 r5 r10 b0 b1 b3 b6 b7
theorem t297 (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b9:B 2 3) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x579 h b0 b1 b6 b9)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4618 h b1 b3 b9 b12)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6324 h r2 r4 r5 r7 r11 r12)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x5428 h r2 r4 r5 r8 r10 r12)
  exact f1x3586 h b1 b9 b10 b11
end A5.App.FQuadSix
