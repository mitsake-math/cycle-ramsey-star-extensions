import A5AppQuadSixT12
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t164 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r12:R 3 4) (r14:R 4 5) (b2:B 0 3) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1548 h b2 b3 b9 b10)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x2580 h b2 b4 b9 b11)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x20594 h r1 r4 r5 r6 r12 r14)
  exact f1x8772 h b2 b6 b9 b13
theorem t163 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 1 2) (r12:R 3 4) (r14:R 4 5) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) (b13:B 3 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x20774 h r1 r2 r5 r8 r12 r14)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x2880 h b6 b8 b9 b11)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x20594 h r1 r4 r5 r6 r12 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t162 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r12:R 3 4) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) (b13:B 3 5) : False:=by
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t163 h r0 r1 r2 r5 r12 r14 b9 b10 b11 b13
  · exact t164 h r0 r1 r5 r12 r14 b2 b9 b10 b11 b13
theorem t161 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r12:R 3 4) (r13:R 3 5) (b3:B 0 4) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1548 h b2 b3 b9 b10)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x3096 h b3 b4 b10 b11)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x12466 h r1 r4 r5 r7 r12 r13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x1728 h b6 b7 b9 b10)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x20594 h r1 r4 r5 r6 r12 r14)
  exact f1x17544 h b3 b7 b10 b14
theorem t160 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r5:R 1 2) (r12:R 3 4) (r13:R 3 5) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x12586 h r1 r3 r5 r8 r12 r13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x2880 h b6 b8 b9 b11)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x24682 h r1 r3 r5 r6 r13 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x3456 h b7 b8 b10 b11)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x12466 h r1 r4 r5 r7 r12 r13)
  exact f1x18704 h b4 b8 b11 b14
theorem t159 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r12:R 3 4) (r13:R 3 5) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t160 h r0 r1 r3 r5 r12 r13 b9 b10 b11
  · exact t161 h r0 r1 r5 r12 r13 b3 b9 b10 b11
theorem t158 (r0:R 0 1) (r1:R 0 2) (r5:R 1 2) (r12:R 3 4) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  rcases h.co 3 5 (by decide) with r13|b13
  · exact t159 h r0 r1 r5 r12 r13 b9 b10 b11
  · exact t162 h r0 r1 r5 r12 b9 b10 b11 b13
theorem t157 (r0:R 0 1) (b9:B 2 3) (b10:B 2 4) (b11:B 2 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x3616 h b5 b9 b10 b11)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x3586 h b1 b9 b10 b11)
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t158 h r0 r1 r5 r12 b9 b10 b11
  · exact t165 h r0 r1 r5 b9 b10 b11 b12
theorem t156 (r0:R 0 1) (r11:R 2 5) (b2:B 0 3) (b9:B 2 3) (b10:B 2 4) (b12:B 3 4) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x5126 h b1 b2 b10 b12)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1548 h b2 b3 b9 b10)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x12804 h b2 b9 b12 b13)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x4676 h b2 b6 b9 b12)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x10442 h r1 r3 r6 r7 r11 r13)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x4768 h b5 b7 b9 b12)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x24682 h r1 r3 r5 r6 r13 r14)
  exact f1x21632 h b7 b10 b12 b14
theorem t155 (r0:R 0 1) (r2:R 0 3) (r11:R 2 5) (b7:B 1 4) (b9:B 2 3) (b10:B 2 4) (b12:B 3 4) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x4768 h b5 b7 b9 b12)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x1728 h b6 b7 b9 b10)
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x21632 h b7 b10 b12 b14)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x18540 h r2 r3 r5 r6 r11 r14)
  exact f1x5256 h b3 b7 b10 b12
theorem t154 (r0:R 0 1) (r2:R 0 3) (r7:R 1 4) (r11:R 2 5) (b9:B 2 3) (b10:B 2 4) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x12864 h b6 b9 b12 b13)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x18630 h r1 r2 r6 r7 r11 r14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4618 h b1 b3 b9 b12)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x18540 h r2 r3 r5 r6 r11 r14)
  exact f1x1570 h b1 b5 b9 b10
theorem t153 (r0:R 0 1) (r2:R 0 3) (r7:R 1 4) (r11:R 2 5) (r13:R 3 5) (b5:B 1 2) (b9:B 2 3) (b10:B 2 4) (b12:B 3 4) : False:=by
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x5216 h b5 b6 b10 b12)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1570 h b1 b5 b9 b10)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x10442 h r1 r3 r6 r7 r11 r13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x18630 h r1 r2 r6 r7 r11 r14)
  exact f1x21512 h b3 b10 b12 b14
end A5.App.FQuadSix
