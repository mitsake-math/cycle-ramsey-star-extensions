import A5AppQuadStarT41
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t686 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (b4:B 0 5) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12940 h r2 r3 r7 r9 r12 r13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25252 h r2 r5 r7 r9 r13 r14)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x139938 h r1 r5 r7 r9 r13 r17)
  exact f1x184320 h b12 b14 b15 b17
theorem t685 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (b4:B 0 5) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t686 h r2 r3 r5 r7 r9 r13 b4 b15 b16 b18
  · exact t687 h r2 r3 r5 r9 r13 b4 b7 b15 b16 b18
theorem t684 (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x327692 h b2 b3 b16 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18856 h r3 r5 r7 r8 r11 r14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x7336 h r3 r5 r7 r10 r11 r12)
  exact f1x17411 h b0 b1 b10 b14
theorem t683 (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x12940 h r2 r3 r7 r9 r12 r13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x20900 h r2 r5 r7 r8 r12 r14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x7460 h r2 r5 r8 r10 r11 r12)
  exact f1x17411 h b0 b1 b10 b14
theorem t682 (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t683 h r2 r5 r7 r8 r9 r11 r12 r13 r15 b0 b1 b4 b16 b18
  · exact t684 h r5 r7 r8 r9 r11 r12 r13 r15 b0 b1 b2 b4 b16 b18
theorem t681 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x41610 h r1 r3 r7 r9 r13 r15)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x41734 h r1 r2 r8 r9 r13 r15)
  exact f1x327692 h b2 b3 b16 b18
theorem t680 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x65681 h b0 b4 b7 b16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t681 h r1 r5 r7 r8 r9 r13 r15 b0 b4 b16 b18
  · exact t682 h r5 r7 r8 r9 r13 r15 b0 b1 b4 b16 b18
theorem t679 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b11:B 2 3) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x333824 h b11 b12 b16 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x537121 h r0 r5 r9 r12 r13 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x327692 h b2 b3 b16 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x41610 h r1 r3 r7 r9 r13 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x13864 h r3 r5 r9 r10 r12 r13)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x19584 h b7 b10 b11 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x25384 h r3 r5 r8 r9 r13 r14)
  exact f1x328064 h b7 b8 b16 b18
theorem t678 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x141857 h r0 r5 r9 r11 r13 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x11812 h r2 r5 r9 r10 r11 r13)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x41734 h r1 r2 r8 r9 r13 r15)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x21760 h b8 b10 b12 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x25252 h r2 r5 r7 r9 r13 r14)
  exact f1x328064 h b7 b8 b16 b18
theorem t677 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t678 h r0 r5 r9 r11 r13 r15 b4 b16 b18
  · exact t679 h r0 r5 r9 r13 r15 b4 b11 b16 b18
theorem t676 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t677 h r0 r5 r9 r13 r15 b4 b16 b18
  · exact t680 h r5 r9 r13 r15 b0 b4 b16 b18
theorem t675 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (b4:B 0 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t676 h r5 r9 r13 r15 b4 b16 b18
  · exact t685 h r5 r9 r13 b4 b15 b16 b18
end A5.App.FQuadStar
