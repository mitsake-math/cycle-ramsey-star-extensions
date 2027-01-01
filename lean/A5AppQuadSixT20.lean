import A5AppQuadSixT19
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t80 (r0:R 0 1) (r4:R 0 5) (r7:R 1 4) (r9:R 2 3) (b3:B 0 4) (b14:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t81 h r0 r4 r7 r9 r10 b3 b14
  · exact t82 h r0 r4 r7 r9 b3 b10 b14
theorem t79 (r0:R 0 1) (r7:R 1 4) (r9:R 2 3) (b3:B 0 4) (b14:B 4 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t80 h r0 r4 r7 r9 b3 b14
  · exact t83 h r0 r7 r9 b3 b4 b14
theorem t78 (r0:R 0 1) (r9:R 2 3) (b3:B 0 4) (b14:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t79 h r0 r7 r9 b3 b14
  · exact t90 h r0 r9 b3 b7 b14
theorem t77 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r9:R 2 3) (r13:R 3 5) (b5:B 1 2) (b8:B 1 5) (b11:B 2 5) (b14:B 4 5) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x17696 h b5 b8 b10 b14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x9873 h r0 r4 r7 r9 r10 r13)
  exact f1x18592 h b5 b7 b11 b14
theorem t76 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r9:R 2 3) (r13:R 3 5) (b8:B 1 5) (b11:B 2 5) (b14:B 4 5) : False:=by
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x8888 h r3 r4 r5 r7 r9 r13)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x3456 h b7 b8 b10 b11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x13361 h r0 r4 r5 r10 r12 r13)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x9336 h r3 r4 r5 r6 r10 r13)
  exact f1x20800 h b6 b8 b12 b14
theorem t75 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (b8:B 1 5) (b11:B 2 5) (b14:B 4 5) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x26880 h b8 b11 b13 b14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x18704 h b4 b8 b11 b14)
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t76 h r0 r3 r4 r5 r9 r13 b8 b11 b14
  · exact t77 h r0 r3 r4 r9 r13 b5 b8 b11 b14
theorem t74 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (r11:R 2 5) (r13:R 3 5) (b4:B 0 5) (b5:B 1 2) (b8:B 1 5) (b14:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x306 h b1 b4 b5 b8)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x17696 h b5 b8 b10 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x11337 h r0 r3 r6 r10 r11 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x340 h b2 b4 b6 b8)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x11397 h r0 r2 r7 r10 r11 r13)
  exact f1x480 h b5 b6 b7 b8
theorem t73 (r0:R 0 1) (r3:R 0 4) (r5:R 1 2) (r9:R 2 3) (r11:R 2 5) (r13:R 3 5) (b4:B 0 5) (b8:B 1 5) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x14377 h r0 r3 r5 r11 r12 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x20500 h b2 b4 b12 b14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x10412 h r2 r3 r5 r7 r11 r13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x20800 h b6 b8 b12 b14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x11337 h r0 r3 r6 r10 r11 r13)
  exact f1x21632 h b7 b10 b12 b14
theorem t72 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (r11:R 2 5) (b4:B 0 5) (b8:B 1 5) (b14:B 4 5) : False:=by
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x24848 h b4 b8 b13 b14)
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t73 h r0 r3 r5 r9 r11 r13 b4 b8 b14
  · exact t74 h r0 r3 r9 r11 r13 b4 b5 b8 b14
theorem t71 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r9:R 2 3) (r11:R 2 5) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b14:B 4 5) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x20800 h b6 b8 b12 b14)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x24768 h b6 b7 b13 b14)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x14377 h r0 r3 r5 r11 r12 r13)
  exact f1x480 h b5 b6 b7 b8
theorem t70 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (r11:R 2 5) (b7:B 1 4) (b8:B 1 5) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x17696 h b5 b8 b10 b14)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6264 h r3 r4 r5 r6 r11 r12)
  exact f1x21632 h b7 b10 b12 b14
theorem t69 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 3) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b7:B 1 4) (b8:B 1 5) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x7249 h r0 r4 r6 r10 r11 r12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x11337 h r0 r3 r6 r10 r11 r13)
  exact f1x12672 h b7 b8 b12 b13
end A5.App.FQuadSix
