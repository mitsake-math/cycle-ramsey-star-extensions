import A5AppQuadSixT20
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t68 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (r11:R 2 5) (b7:B 1 4) (b8:B 1 5) (b14:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t69 h r0 r3 r4 r6 r9 r10 r11 b7 b8 b14
  · exact t70 h r0 r3 r4 r6 r9 r11 b7 b8 b10 b14
theorem t67 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r9:R 2 3) (r11:R 2 5) (b7:B 1 4) (b8:B 1 5) (b14:B 4 5) : False:=by
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t68 h r0 r3 r4 r6 r9 r11 b7 b8 b14
  · exact t71 h r0 r3 r4 r9 r11 b6 b7 b8 b14
theorem t66 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 4) (r9:R 2 3) (r11:R 2 5) (b8:B 1 5) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6801 h r0 r4 r7 r9 r11 r12)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x2776 h r3 r4 r6 r7 r9 r11)
  exact f1x20800 h b6 b8 b12 b14
theorem t65 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r9:R 2 3) (r11:R 2 5) (b8:B 1 5) (b14:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t66 h r0 r3 r4 r7 r9 r11 b8 b14
  · exact t67 h r0 r3 r4 r9 r11 b7 b8 b14
theorem t64 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (r11:R 2 5) (b8:B 1 5) (b14:B 4 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t65 h r0 r3 r4 r9 r11 b8 b14
  · exact t72 h r0 r3 r9 r11 b4 b8 b14
theorem t63 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (b8:B 1 5) (b14:B 4 5) : False:=by
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t64 h r0 r3 r9 r11 b8 b14
  · exact t75 h r0 r3 r9 b8 b11 b14
theorem t62 (r0:R 0 1) (r3:R 0 4) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (b10:B 2 4) (b11:B 2 5) (b12:B 3 4) (b14:B 4 5) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x15360 h b10 b11 b12 b13)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x5126 h b1 b2 b10 b12)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x17426 h b1 b4 b10 b14)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x8888 h r3 r4 r5 r7 r9 r13)
  exact f1x3106 h b1 b5 b10 b11
theorem t61 (r0:R 0 1) (r3:R 0 4) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (r11:R 2 5) (b10:B 2 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x2956 h r2 r3 r7 r8 r9 r11)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x5126 h b1 b2 b10 b12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x20500 h b2 b4 b12 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x2776 h r3 r4 r6 r7 r9 r11)
  exact f1x12356 h b2 b6 b12 b13
theorem t60 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (b10:B 2 4) (b12:B 3 4) (b14:B 4 5) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x21632 h b7 b10 b12 b14)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t61 h r0 r3 r7 r8 r9 r11 b10 b12 b14
  · exact t62 h r0 r3 r7 r8 r9 b10 b11 b12 b14
theorem t59 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (r12:R 3 4) (b5:B 1 2) (b10:B 2 4) (b11:B 2 5) (b14:B 4 5) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x18592 h b5 b7 b11 b14)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x3106 h b1 b5 b10 b11)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x5010 h r1 r4 r7 r8 r9 r12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9098 h r1 r3 r7 r8 r9 r13)
  exact f1x26640 h b4 b11 b13 b14
theorem t58 (r0:R 0 1) (r3:R 0 4) (r5:R 1 2) (r8:R 1 5) (r9:R 2 3) (r12:R 3 4) (b10:B 2 4) (b11:B 2 5) (b14:B 4 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x4920 h r3 r4 r5 r8 r9 r12)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x17426 h b1 b4 b10 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x12586 h r1 r3 r5 r8 r12 r13)
  exact f1x26640 h b4 b11 b13 b14
theorem t57 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (r12:R 3 4) (b10:B 2 4) (b14:B 4 5) : False:=by
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6921 h r0 r3 r8 r9 r11 r12)
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t58 h r0 r3 r5 r8 r9 r12 b10 b11 b14
  · exact t59 h r0 r3 r8 r9 r12 b5 b10 b11 b14
end A5.App.FQuadSix
