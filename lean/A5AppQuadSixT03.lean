import A5AppQuadSixT02
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t284 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) (b13:B 3 5) (b14:B 4 5) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1940 h r2 r4 r7 r8 r9 r10)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2956 h r2 r3 r7 r8 r9 r11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x15360 h b10 b11 b12 b13
theorem t283 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17076 h r2 r4 r5 r7 r9 r14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8888 h r3 r4 r5 r7 r9 r13)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t284 h r2 r3 r4 r5 r7 r8 r9 b0 b1 b6 b13 b14
  · exact t285 h r2 r3 r4 r5 r7 r9 b0 b1 b6 b8 b13 b14
theorem t282 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) (b6:B 1 3) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x579 h b0 b1 b6 b9)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t283 h r2 r3 r4 r5 r7 r9 b0 b1 b6
  · exact t286 h r2 r3 r4 r5 r9 b0 b1 b6 b7
theorem t281 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (b0:B 0 1) (b1:B 0 2) (b10:B 2 4) (b11:B 2 5) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x3586 h b1 b9 b10 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17076 h r2 r4 r5 r7 r9 r14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8888 h r3 r4 r5 r7 r9 r13)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x15360 h b10 b11 b12 b13
theorem t280 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r11:R 2 5) (b0:B 0 1) (b1:B 0 2) (b10:B 2 4) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18540 h r2 r3 r5 r6 r11 r14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6324 h r2 r4 r5 r7 r11 r12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10412 h r2 r3 r5 r7 r11 r13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x2776 h r3 r4 r6 r7 r9 r11)
  exact f1x26112 h b9 b10 b13 b14
theorem t279 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (b0:B 0 1) (b1:B 0 2) (b10:B 2 4) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x1155 h b0 b1 b7 b10)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t280 h r2 r3 r4 r5 r6 r7 r11 b0 b1 b10
  · exact t281 h r2 r3 r4 r5 r6 r7 b0 b1 b10 b11
theorem t278 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b8:B 1 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2307 h b0 b1 b8 b11)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x3284 h r2 r4 r6 r7 r10 r11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6264 h r3 r4 r5 r6 r11 r12)
  exact f1x12672 h b7 b8 b12 b13
theorem t277 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b13:B 3 5) (b14:B 4 5) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x3404 h r2 r3 r6 r8 r10 r11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5428 h r2 r4 r5 r8 r10 r12)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x1880 h r3 r4 r6 r8 r9 r10)
  exact f1x23040 h b9 b11 b12 b14
theorem t276 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17524 h r2 r4 r5 r6 r10 r14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9336 h r3 r4 r5 r6 r10 r13)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t277 h r2 r3 r4 r5 r6 r8 r10 b0 b1 b13 b14
  · exact t278 h r2 r3 r4 r5 r6 r10 b0 b1 b8 b13 b14
theorem t275 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t276 h r2 r3 r4 r5 r6 r10 b0 b1
  · exact t279 h r2 r3 r4 r5 r6 b0 b1 b10
theorem t274 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t275 h r2 r3 r4 r5 r6 b0 b1
  · exact t282 h r2 r3 r4 r5 b0 b1 b6
theorem t273 (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t274 h r2 r3 r4 r5 b0 b1
  · exact t287 h r2 r3 r5 b0 b1 b4
end A5.App.FQuadSix
