import A5AppQuadSixT17
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t104 (r0:R 0 1) (r1:R 0 2) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b6:B 1 3) (b7:B 1 4) (b8:B 1 5) (b9:B 2 3) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x480 h b5 b6 b7 b8)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x13361 h r0 r4 r5 r10 r12 r13)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x14377 h r0 r3 r5 r11 r12 r13)
  exact f1x408 h b3 b4 b7 b8
theorem t103 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b7:B 1 4) (b8:B 1 5) (b9:B 2 3) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x7249 h r0 r4 r6 r10 r11 r12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x22595 h r0 r1 r6 r11 r12 r14)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x11337 h r0 r3 r6 r10 r11 r13)
  exact f1x408 h b3 b4 b7 b8
theorem t102 (r0:R 0 1) (r1:R 0 2) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b9:B 2 3) : False:=by
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x14467 h r0 r1 r7 r11 r12 r13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x13571 h r0 r1 r8 r10 r12 r13)
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t103 h r0 r1 r6 r10 r11 r12 r13 b7 b8 b9
  · exact t104 h r0 r1 r10 r11 r12 r13 b6 b7 b8 b9
theorem t101 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r12:R 3 4) (r13:R 3 5) (b9:B 2 3) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t102 h r0 r1 r10 r11 r12 r13 b9
  · exact t105 h r0 r10 r11 r12 r13 b1 b9
theorem t100 (r0:R 0 1) (r10:R 2 4) (r11:R 2 5) (r13:R 3 5) (b9:B 2 3) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t101 h r0 r10 r11 r12 r13 b9
  · exact t110 h r0 r10 r11 r13 b9 b12
theorem t99 (r0:R 0 1) (r10:R 2 4) (r13:R 3 5) (b9:B 2 3) : False:=by
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t100 h r0 r10 r11 r13 b9
  · exact t113 h r0 r10 r13 b9 b11
theorem t98 (r0:R 0 1) (r10:R 2 4) (b9:B 2 3) : False:=by
  rcases h.co 3 5 (by decide) with r13|b13
  · exact t99 h r0 r10 r13 b9
  · exact t120 h r0 r10 b9 b13
theorem t97 (r0:R 0 1) (b9:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t98 h r0 r10 b9
  · exact t139 h r0 b9 b10
theorem t96 (r0:R 0 1) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (r12:R 3 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b7:B 1 4) (b14:B 4 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x170 h b1 b3 b5 b7)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x18442 h b1 b3 b11 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x7429 h r0 r2 r8 r10 r11 r12)
  exact f1x30 h b1 b2 b3 b4
theorem t95 (r0:R 0 1) (r1:R 0 2) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (r12:R 3 4) (b3:B 0 4) (b4:B 0 5) (b7:B 1 4) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x13571 h r0 r1 r8 r10 r12 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x24588 h b2 b3 b13 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x7429 h r0 r2 r8 r10 r11 r12)
  exact f1x26640 h b4 b11 b13 b14
theorem t94 (r0:R 0 1) (r9:R 2 3) (r10:R 2 4) (r12:R 3 4) (b3:B 0 4) (b4:B 0 5) (b7:B 1 4) (b14:B 4 5) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x408 h b3 b4 b7 b8)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t95 h r0 r1 r8 r9 r10 r12 b3 b4 b7 b14
  · exact t96 h r0 r8 r9 r10 r12 b1 b3 b4 b7 b14
theorem t93 (r0:R 0 1) (r4:R 0 5) (r9:R 2 3) (r10:R 2 4) (r12:R 3 4) (b3:B 0 4) (b5:B 1 2) (b7:B 1 4) (b14:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x170 h b1 b3 b5 b7)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x18592 h b5 b7 b11 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x7249 h r0 r4 r6 r10 r11 r12)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x204 h b2 b3 b6 b7)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x7429 h r0 r2 r8 r10 r11 r12)
  exact f1x480 h b5 b6 b7 b8
end A5.App.FQuadSix
