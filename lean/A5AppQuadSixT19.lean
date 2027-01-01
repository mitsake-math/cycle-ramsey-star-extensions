import A5AppQuadSixT18
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t92 (r0:R 0 1) (r4:R 0 5) (r5:R 1 2) (r9:R 2 3) (r10:R 2 4) (r12:R 3 4) (b3:B 0 4) (b7:B 1 4) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x13361 h r0 r4 r5 r10 r12 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x24588 h b2 b3 b13 b14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x5428 h r2 r4 r5 r8 r10 r12)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x24768 h b6 b7 b13 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x7249 h r0 r4 r6 r10 r11 r12)
  exact f1x26880 h b8 b11 b13 b14
theorem t91 (r0:R 0 1) (r4:R 0 5) (r9:R 2 3) (r10:R 2 4) (r12:R 3 4) (b3:B 0 4) (b7:B 1 4) (b14:B 4 5) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t92 h r0 r4 r5 r9 r10 r12 b3 b7 b14
  · exact t93 h r0 r4 r9 r10 r12 b3 b5 b7 b14
theorem t90 (r0:R 0 1) (r9:R 2 3) (b3:B 0 4) (b7:B 1 4) (b14:B 4 5) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x20616 h b3 b7 b12 b14)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x17544 h b3 b7 b10 b14)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t91 h r0 r4 r9 r10 r12 b3 b7 b14
  · exact t94 h r0 r9 r10 r12 b3 b4 b7 b14
theorem t89 (r0:R 0 1) (r7:R 1 4) (r9:R 2 3) (b3:B 0 4) (b4:B 0 5) (b11:B 2 5) (b14:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x18442 h b1 b3 b11 b14)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x3096 h b3 b4 b10 b11)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x26640 h b4 b11 b13 b14)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x18704 h b4 b8 b11 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x13571 h r0 r1 r8 r10 r12 r13)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x9606 h r1 r2 r7 r8 r10 r13)
  exact f1x20500 h b2 b4 b12 b14
theorem t88 (r0:R 0 1) (r7:R 1 4) (r9:R 2 3) (r11:R 2 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b14:B 4 5) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x20500 h b2 b4 b12 b14)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x24588 h b2 b3 b13 b14)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x14467 h r0 r1 r7 r11 r12 r13)
  exact f1x30 h b1 b2 b3 b4
theorem t87 (r0:R 0 1) (r2:R 0 3) (r7:R 1 4) (r9:R 2 3) (r11:R 2 5) (b3:B 0 4) (b4:B 0 5) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x17426 h b1 b4 b10 b14)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x21512 h b3 b10 b12 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x14467 h r0 r1 r7 r11 r12 r13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x6534 h r1 r2 r7 r8 r11 r12)
  exact f1x24848 h b4 b8 b13 b14
theorem t86 (r0:R 0 1) (r2:R 0 3) (r7:R 1 4) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b3:B 0 4) (b4:B 0 5) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x11397 h r0 r2 r7 r10 r11 r13)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x7429 h r0 r2 r8 r10 r11 r12)
  exact f1x24848 h b4 b8 b13 b14
theorem t85 (r0:R 0 1) (r2:R 0 3) (r7:R 1 4) (r9:R 2 3) (r11:R 2 5) (b3:B 0 4) (b4:B 0 5) (b14:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t86 h r0 r2 r7 r9 r10 r11 b3 b4 b14
  · exact t87 h r0 r2 r7 r9 r11 b3 b4 b10 b14
theorem t84 (r0:R 0 1) (r7:R 1 4) (r9:R 2 3) (r11:R 2 5) (b3:B 0 4) (b4:B 0 5) (b14:B 4 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t85 h r0 r2 r7 r9 r11 b3 b4 b14
  · exact t88 h r0 r7 r9 r11 b2 b3 b4 b14
theorem t83 (r0:R 0 1) (r7:R 1 4) (r9:R 2 3) (b3:B 0 4) (b4:B 0 5) (b14:B 4 5) : False:=by
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t84 h r0 r7 r9 r11 b3 b4 b14
  · exact t89 h r0 r7 r9 b3 b4 b11 b14
theorem t82 (r0:R 0 1) (r4:R 0 5) (r7:R 1 4) (r9:R 2 3) (b3:B 0 4) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x21512 h b3 b10 b12 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6801 h r0 r4 r7 r9 r11 r12)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x18442 h b1 b3 b11 b14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x5010 h r1 r4 r7 r8 r9 r12)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x17696 h b5 b8 b10 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x12466 h r1 r4 r5 r7 r12 r13)
  exact f1x26880 h b8 b11 b13 b14
theorem t81 (r0:R 0 1) (r4:R 0 5) (r7:R 1 4) (r9:R 2 3) (r10:R 2 4) (b3:B 0 4) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9873 h r0 r4 r7 r9 r10 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x24588 h b2 b3 b13 b14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x1940 h r2 r4 r7 r8 r9 r10)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x26880 h b8 b11 b13 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6801 h r0 r4 r7 r9 r11 r12)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x3284 h r2 r4 r6 r7 r10 r11)
  exact f1x20800 h b6 b8 b12 b14
end A5.App.FQuadSix
