import A5AppQuadSixT14
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t140 (r0:R 0 1) (r11:R 2 5) (b9:B 2 3) (b10:B 2 4) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t141 h r0 r11 r12 b9 b10
  · exact t148 h r0 r11 b9 b10 b12
theorem t139 (r0:R 0 1) (b9:B 2 3) (b10:B 2 4) : False:=by
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t140 h r0 r11 b9 b10
  · exact t157 h r0 b9 b10 b11
theorem t138 (r0:R 0 1) (r2:R 0 3) (r6:R 1 3) (r10:R 2 4) (r14:R 4 5) (b1:B 0 2) (b9:B 2 3) (b11:B 2 5) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4618 h b1 b3 b9 b12)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8722 h b1 b4 b9 b13)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x17524 h r2 r4 r5 r6 r10 r14)
  exact f1x2594 h b1 b5 b9 b11
theorem t137 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r10:R 2 4) (r14:R 4 5) (b9:B 2 3) (b11:B 2 5) (b12:B 3 4) (b13:B 3 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x17734 h r1 r2 r6 r8 r10 r14)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x8992 h b5 b8 b9 b13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x17524 h r2 r4 r5 r6 r10 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t136 (r0:R 0 1) (r2:R 0 3) (r6:R 1 3) (r10:R 2 4) (b9:B 2 3) (b11:B 2 5) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x23040 h b9 b11 b12 b14)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t137 h r0 r1 r2 r6 r10 r14 b9 b11 b12 b13
  · exact t138 h r0 r2 r6 r10 r14 b1 b9 b11 b12 b13
theorem t135 (r0:R 0 1) (r2:R 0 3) (r6:R 1 3) (r10:R 2 4) (r11:R 2 5) (b3:B 0 4) (b9:B 2 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x4618 h b1 b3 b9 b12)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x12312 h b3 b4 b12 b13)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x3284 h r2 r4 r6 r7 r10 r11)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x4768 h b5 b7 b9 b12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17524 h r2 r4 r5 r6 r10 r14)
  exact f1x20616 h b3 b7 b12 b14
theorem t134 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 3) (r10:R 2 4) (r11:R 2 5) (b9:B 2 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x3404 h r2 r3 r6 r8 r10 r11)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x8992 h b5 b8 b9 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18540 h r2 r3 r5 r6 r11 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x12672 h b7 b8 b12 b13)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x3284 h r2 r4 r6 r7 r10 r11)
  exact f1x24848 h b4 b8 b13 b14
theorem t133 (r0:R 0 1) (r2:R 0 3) (r6:R 1 3) (r10:R 2 4) (r11:R 2 5) (b9:B 2 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t134 h r0 r2 r3 r6 r10 r11 b9 b12 b13
  · exact t135 h r0 r2 r6 r10 r11 b3 b9 b12 b13
theorem t132 (r0:R 0 1) (r10:R 2 4) (b9:B 2 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x12864 h b6 b9 b12 b13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x12804 h b2 b9 b12 b13)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t133 h r0 r2 r6 r10 r11 b9 b12 b13
  · exact t136 h r0 r2 r6 r10 b9 b11 b12 b13
theorem t131 (r0:R 0 1) (r10:R 2 4) (r12:R 3 4) (b4:B 0 5) (b9:B 2 3) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x8722 h b1 b4 b9 b13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2580 h b2 b4 b9 b11)
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x26640 h b4 b11 b13 b14)
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x10512 h b4 b8 b11 b13)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x20774 h r1 r2 r5 r8 r12 r14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x17734 h r1 r2 r6 r8 r10 r14)
  exact f1x10336 h b5 b6 b11 b13
theorem t130 (r0:R 0 1) (r4:R 0 5) (r10:R 2 4) (r12:R 3 4) (b5:B 1 2) (b9:B 2 3) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x8992 h b5 b8 b9 b13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x10336 h b5 b6 b11 b13)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x5458 h r1 r4 r6 r8 r10 r12)
  exact f1x2594 h b1 b5 b9 b11
theorem t129 (r0:R 0 1) (r4:R 0 5) (r5:R 1 2) (r10:R 2 4) (r12:R 3 4) (b2:B 0 3) (b9:B 2 3) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x10246 h b1 b2 b11 b13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x8772 h b2 b6 b9 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x20594 h r1 r4 r5 r6 r12 r14)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x5458 h r1 r4 r6 r8 r10 r12)
  exact f1x26880 h b8 b11 b13 b14
end A5.App.FQuadSix
