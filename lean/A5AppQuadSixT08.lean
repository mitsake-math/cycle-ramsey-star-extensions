import A5AppQuadSixT07
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t224 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b11:B 2 5) : False:=by
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x17106 h r1 r4 r6 r7 r9 r14)
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t225 h r1 r2 r4 r5 r6 r7 r14 b0 b3 b9 b11
  · exact t226 h r1 r2 r4 r6 r7 r14 b0 b3 b5 b9 b11
theorem t223 (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r7:R 1 4) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x18630 h r1 r2 r6 r7 r11 r14)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t224 h r1 r2 r4 r6 r7 r14 b0 b3 b11
  · exact t227 h r1 r2 r6 r7 r14 b0 b3 b4 b11
theorem t222 (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t223 h r1 r2 r6 r7 r14 b0 b3
  · exact t228 h r1 r2 r6 r14 b0 b3 b7
theorem t221 (r1:R 0 2) (r6:R 1 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t222 h r1 r2 r6 r14 b0 b3
  · exact t231 h r1 r6 r14 b0 b2 b3
theorem t220 (r1:R 0 2) (r6:R 1 3) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 4 5 (by decide) with r14|b14
  · exact t221 h r1 r6 r14 b0 b3
  · exact t234 h r1 r6 b0 b3 b14
theorem t219 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (b0:B 0 1) (b5:B 1 2) (b8:B 1 5) (b9:B 2 3) (b11:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x549 h b0 b2 b5 b9)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x8992 h b5 b8 b9 b13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x9426 h r1 r4 r6 r7 r10 r13)
  exact f1x3616 h b5 b9 b10 b11
theorem t218 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b5:B 1 2) (b8:B 1 5) (b11:B 2 5) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17106 h r1 r4 r6 r7 r9 r14)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x17696 h b5 b8 b10 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9426 h r1 r4 r6 r7 r10 r13)
  exact f1x26880 h b8 b11 b13 b14
theorem t217 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r7:R 1 4) (b0:B 0 1) (b5:B 1 2) (b8:B 1 5) (b11:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x2097 h b0 b4 b5 b11)
  rcases h.co 2 3 (by decide) with r9|b9
  · exact t218 h r1 r3 r4 r6 r7 r9 b0 b5 b8 b11
  · exact t219 h r1 r3 r4 r6 r7 b0 b5 b8 b9 b11
theorem t216 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r7:R 1 4) (r11:R 2 5) (b0:B 0 1) (b5:B 1 2) (b8:B 1 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10442 h r1 r3 r6 r7 r11 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x8453 h b0 b2 b8 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18630 h r1 r2 r6 r7 r11 r14)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x8992 h b5 b8 b9 b13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x2776 h r3 r4 r6 r7 r9 r11)
  exact f1x24848 h b4 b8 b13 b14
theorem t215 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (b0:B 0 1) (b5:B 1 2) (b8:B 1 5) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x417 h b0 b5 b7 b8)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t216 h r1 r3 r6 r7 r11 b0 b5 b8
  · exact t217 h r1 r3 r6 r7 b0 b5 b8 b11
theorem t214 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (b0:B 0 1) (b8:B 1 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x26880 h b8 b11 b13 b14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x24848 h b4 b8 b13 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6264 h r3 r4 r5 r6 r11 r12)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x12672 h b7 b8 b12 b13)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x3284 h r2 r4 r6 r7 r10 r11)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x2776 h r3 r4 r6 r7 r9 r11)
  exact f1x26112 h b9 b10 b13 b14
theorem t213 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r14:R 4 5) (b0:B 0 1) (b8:B 1 5) (b13:B 3 5) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x18540 h r2 r3 r5 r6 r11 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x10512 h b4 b8 b11 b13)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x20594 h r1 r4 r5 r6 r12 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x17524 h r2 r4 r5 r6 r10 r14)
  exact f1x15360 h b10 b11 b12 b13
end A5.App.FQuadSix
