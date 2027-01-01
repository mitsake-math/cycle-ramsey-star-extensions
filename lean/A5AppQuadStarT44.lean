import A5AppQuadStarT43
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t662 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b7:B 1 3) (b16:B 3 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t663 h r0 r5 r9 r11 r13 r18 b4 b7 b16
  · exact t668 h r0 r5 r9 r13 r18 b4 b7 b11 b16
theorem t661 (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540682 h b1 b3 b14 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x787108 h r2 r5 r7 r9 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x797824 h r7 r10 r11 r13 r18 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x17411 h b0 b1 b10 b14)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x530593 h r0 r5 r7 r11 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x141857 h r0 r5 r9 r11 r13 r17)
  exact f1x147462 h b1 b2 b14 b17
theorem t660 (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b16:B 3 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x25252 h r2 r5 r7 r9 r13 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x805504 h r7 r9 r11 r14 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x320640 h r7 r10 r13 r14 r15 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x525321 h b0 b3 b10 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x51489 h r0 r5 r8 r11 r14 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x141857 h r0 r5 r9 r11 r13 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t659 (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b16:B 3 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t660 h r5 r7 r9 r11 r13 r14 r15 r18 b1 b3 b4 b16
  · exact t661 h r5 r7 r9 r11 r13 r15 r18 b1 b3 b4 b14 b16
theorem t658 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x7336 h r3 r5 r7 r10 r11 r12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x271464 h r3 r5 r6 r10 r13 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x797824 h r7 r10 r11 r13 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18856 h r3 r5 r7 r8 r11 r14)
  exact f1x147462 h b1 b2 b14 b17
theorem t657 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12940 h r2 r3 r7 r9 r12 r13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x11020 h r2 r3 r8 r9 r11 r13)
  exact f1x4355 h b0 b1 b8 b12
theorem t656 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b16:B 3 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x393896 h r3 r5 r7 r9 r17 r18)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t657 h r2 r3 r5 r7 r9 r11 r13 r18 b0 b1 b4 b16 b17
  · exact t658 h r3 r5 r7 r9 r11 r13 r18 b0 b1 b2 b4 b16 b17
theorem t655 (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t656 h r3 r5 r7 r9 r11 r13 r18 b1 b4 b16
  · exact t659 h r5 r7 r9 r11 r13 r18 b1 b3 b4 b16
theorem t654 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264842 h r1 r3 r7 r9 r11 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41610 h r1 r3 r7 r9 r13 r15)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x280074 h r1 r3 r9 r10 r14 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25384 h r3 r5 r8 r9 r13 r14)
  exact f1x165120 h b8 b10 b15 b17
theorem t653 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x264842 h r1 r3 r7 r9 r11 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x797824 h r7 r10 r11 r13 r18 r19)
  exact f1x132101 h b0 b2 b10 b17
theorem t652 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537121 h r0 r5 r9 r12 r13 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x803331 h r0 r1 r9 r14 r18 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t651 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x787042 h r1 r5 r6 r9 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x533282 h r1 r5 r8 r9 r13 r19)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t652 h r0 r1 r5 r7 r9 r13 r18 r19 b2 b4 b6 b8 b16 b17
  · exact t653 h r1 r5 r7 r9 r13 r18 r19 b0 b2 b4 b6 b8 b16 b17
end A5.App.FQuadStar
