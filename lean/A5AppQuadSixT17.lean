import A5AppQuadSixT16
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t116 (r0:R 0 1) (r1:R 0 2) (r10:R 2 4) (r13:R 3 5) (b9:B 2 3) (b11:B 2 5) (b12:B 3 4) : False:=by
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x23040 h b9 b11 b12 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x25667 h r0 r1 r6 r10 r13 r14)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x2880 h b6 b8 b9 b11)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x4676 h b2 b6 b9 b12)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x25637 h r0 r2 r5 r10 r13 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x9606 h r1 r2 r7 r8 r10 r13)
  exact f1x4768 h b5 b7 b9 b12
theorem t115 (r0:R 0 1) (r1:R 0 2) (r10:R 2 4) (r12:R 3 4) (r13:R 3 5) (b9:B 2 3) (b11:B 2 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x13571 h r0 r1 r8 r10 r12 r13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x2880 h b6 b8 b9 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x25667 h r0 r1 r6 r10 r13 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x18704 h b4 b8 b11 b14)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x13361 h r0 r4 r5 r10 r12 r13)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x9426 h r1 r4 r6 r7 r10 r13)
  exact f1x18592 h b5 b7 b11 b14
theorem t114 (r0:R 0 1) (r1:R 0 2) (r10:R 2 4) (r13:R 3 5) (b9:B 2 3) (b11:B 2 5) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t115 h r0 r1 r10 r12 r13 b9 b11
  · exact t116 h r0 r1 r10 r13 b9 b11 b12
theorem t113 (r0:R 0 1) (r10:R 2 4) (r13:R 3 5) (b9:B 2 3) (b11:B 2 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t114 h r0 r1 r10 r13 b9 b11
  · exact t117 h r0 r10 r13 b1 b9 b11
theorem t112 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r13:R 3 5) (b2:B 0 3) (b9:B 2 3) (b12:B 3 4) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x4676 h b2 b6 b9 b12)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x11337 h r0 r3 r6 r10 r11 r13)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x4618 h b1 b3 b9 b12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x25667 h r0 r1 r6 r10 r13 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x20500 h b2 b4 b12 b14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x9426 h r1 r4 r6 r7 r10 r13)
  exact f1x20616 h b3 b7 b12 b14
theorem t111 (r0:R 0 1) (r2:R 0 3) (r10:R 2 4) (r11:R 2 5) (r13:R 3 5) (b9:B 2 3) (b12:B 3 4) : False:=by
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x11397 h r0 r2 r7 r10 r11 r13)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x4768 h b5 b7 b9 b12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x25637 h r0 r2 r5 r10 r13 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x20616 h b3 b7 b12 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x11337 h r0 r3 r6 r10 r11 r13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x9516 h r2 r3 r5 r8 r10 r13)
  exact f1x20800 h b6 b8 b12 b14
theorem t110 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r13:R 3 5) (b9:B 2 3) (b12:B 3 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t111 h r0 r2 r10 r11 r13 b9 b12
  · exact t112 h r0 r10 r11 r13 b2 b9 b12
theorem t109 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b1:B 0 2) (b2:B 0 3) (b5:B 1 2) (b9:B 2 3) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x102 h b1 b2 b5 b6)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x7249 h r0 r4 r6 r10 r11 r12)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x11337 h r0 r3 r6 r10 r11 r13)
  exact f1x30 h b1 b2 b3 b4
theorem t108 (r0:R 0 1) (r2:R 0 3) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b1:B 0 2) (b5:B 1 2) (b9:B 2 3) : False:=by
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x11397 h r0 r2 r7 r10 r11 r13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x7429 h r0 r2 r8 r10 r11 r12)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x170 h b1 b3 b5 b7)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x11337 h r0 r3 r6 r10 r11 r13)
  exact f1x480 h b5 b6 b7 b8
theorem t107 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b1:B 0 2) (b5:B 1 2) (b9:B 2 3) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t108 h r0 r2 r10 r11 r12 r13 b1 b5 b9
  · exact t109 h r0 r10 r11 r12 r13 b1 b2 b5 b9
theorem t106 (r0:R 0 1) (r5:R 1 2) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b1:B 0 2) (b9:B 2 3) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x13361 h r0 r4 r5 r10 r12 r13)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x14377 h r0 r3 r5 r11 r12 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x30 h b1 b2 b3 b4)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x25637 h r0 r2 r5 r10 r13 r14)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x11397 h r0 r2 r7 r10 r11 r13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x7429 h r0 r2 r8 r10 r11 r12)
  exact f1x408 h b3 b4 b7 b8
theorem t105 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b1:B 0 2) (b9:B 2 3) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t106 h r0 r5 r10 r11 r12 r13 b1 b9
  · exact t107 h r0 r10 r11 r12 r13 b1 b5 b9
end A5.App.FQuadSix
