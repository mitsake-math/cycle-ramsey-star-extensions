import A5AppQuadSixC02
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t320 (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 1 2) (b7:B 1 4) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1155 h b0 b1 b7 b10)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x1880 h r3 r4 r6 r8 r9 r10)
  exact f1x417 h b0 b5 b7 b8
theorem t319 (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 1 2) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2776 h r3 r4 r6 r7 r9 r11)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1880 h r3 r4 r6 r8 r9 r10)
  exact f1x3106 h b1 b5 b10 b11
theorem t318 (r3:R 0 4) (r4:R 0 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b5:B 1 2) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x549 h b0 b2 b5 b9)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x102 h b1 b2 b5 b6)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t319 h r3 r4 r6 r7 r9 b0 b1 b2 b5
  · exact t320 h r3 r4 r6 r9 b0 b1 b2 b5 b7
theorem t317 (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 3) (b7:B 1 4) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1155 h b0 b1 b7 b10)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4229 h b0 b2 b7 b12)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x449 h b0 b6 b7 b8
theorem t316 (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 3) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x8888 h r3 r4 r5 r7 r9 r13)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x8453 h b0 b2 b8 b13)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x12356 h b2 b6 b12 b13
theorem t315 (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b6:B 1 3) : False:=by
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x579 h b0 b1 b6 b9)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t316 h r3 r4 r5 r7 r9 b0 b1 b2 b6
  · exact t317 h r3 r4 r5 r9 b0 b1 b2 b6 b7
theorem t314 (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b10:B 2 4) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x1155 h b0 b1 b7 b10)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x5126 h b1 b2 b10 b12)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6264 h r3 r4 r5 r6 r11 r12)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2307 h b0 b1 b8 b11)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x3586 h b1 b9 b10 b11
theorem t313 (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9336 h r3 r4 r5 r6 r10 r13)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x8453 h b0 b2 b8 b13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x1880 h r3 r4 r6 r8 r9 r10)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x10246 h b1 b2 b11 b13)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6264 h r3 r4 r5 r6 r11 r12)
  exact f1x12804 h b2 b9 b12 b13
theorem t312 (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t313 h r3 r4 r5 r6 r10 b0 b1 b2
  · exact t314 h r3 r4 r5 r6 b0 b1 b2 b10
theorem t311 (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t312 h r3 r4 r5 r6 b0 b1 b2
  · exact t315 h r3 r4 r5 b0 b1 b2 b6
theorem t310 (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x23 h b0 b1 b2 b4)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x15 h b0 b1 b2 b3)
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t311 h r3 r4 r5 b0 b1 b2
  · exact t318 h r3 r4 b0 b1 b2 b5
theorem t309 (r2:R 0 3) (b0:B 0 1) (b1:B 0 2) (b5:B 1 2) (b7:B 1 4) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1155 h b0 b1 b7 b10)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x170 h b1 b3 b5 b7)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x417 h b0 b5 b7 b8)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x225 h b0 b5 b6 b7)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x3404 h r2 r3 r6 r8 r10 r11)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x2097 h b0 b4 b5 b11)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x1880 h r3 r4 r6 r8 r9 r10)
  exact f1x2594 h b1 b5 b9 b11
end A5.App.FQuadSix
