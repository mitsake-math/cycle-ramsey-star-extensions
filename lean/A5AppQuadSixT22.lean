import A5AppQuadSixT21
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t56 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (b10:B 2 4) (b14:B 4 5) : False:=by
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t57 h r0 r3 r8 r9 r12 b10 b14
  · exact t60 h r0 r3 r8 r9 b10 b12 b14
theorem t55 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (b11:B 2 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x26640 h b4 b11 b13 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x1880 h r3 r4 r6 r8 r9 r10)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x10336 h b5 b6 b11 b13)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x4920 h r3 r4 r5 r8 r9 r12)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x24768 h b6 b7 b13 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1940 h r2 r4 r7 r8 r9 r10)
  exact f1x12356 h b2 b6 b12 b13
theorem t54 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b2:B 0 3) (b12:B 3 4) (b13:B 3 5) (b14:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x20500 h b2 b4 b12 b14)
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x1880 h r3 r4 r6 r8 r9 r10)
  exact f1x12356 h b2 b6 b12 b13
theorem t53 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b12:B 3 4) (b13:B 3 5) (b14:B 4 5) : False:=by
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x3404 h r2 r3 r6 r8 r10 r11)
  have b7:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r7 => f0x2956 h r2 r3 r7 r8 r9 r11)
  exact f1x24768 h b6 b7 b13 b14
theorem t52 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (r11:R 2 5) (b13:B 3 5) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6921 h r0 r3 r8 r9 r11 r12)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t53 h r0 r2 r3 r8 r9 r10 r11 b12 b13 b14
  · exact t54 h r0 r3 r8 r9 r10 r11 b2 b12 b13 b14
theorem t51 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (r10:R 2 4) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9993 h r0 r3 r8 r9 r10 r13)
  rcases h.co 2 5 (by decide) with r11|b11
  · exact t52 h r0 r3 r8 r9 r10 r11 b13 b14
  · exact t55 h r0 r3 r8 r9 r10 b11 b13 b14
theorem t50 (r0:R 0 1) (r3:R 0 4) (r8:R 1 5) (r9:R 2 3) (b14:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t51 h r0 r3 r8 r9 r10 b14
  · exact t56 h r0 r3 r8 r9 b10 b14
theorem t49 (r0:R 0 1) (r3:R 0 4) (r9:R 2 3) (b14:B 4 5) : False:=by
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t50 h r0 r3 r8 r9 b14
  · exact t63 h r0 r3 r9 b8 b14
theorem t48 (r0:R 0 1) (r9:R 2 3) (b14:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t49 h r0 r3 r9 b14
  · exact t78 h r0 r9 b3 b14
theorem t47 (r0:R 0 1) (r4:R 0 5) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b10:B 2 4) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x5126 h b1 b2 b10 b12)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have r6:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b6 => f1x102 h b1 b2 b5 b6)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x170 h b1 b3 b5 b7)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6801 h r0 r4 r7 r9 r11 r12)
  exact f1x3106 h b1 b5 b10 b11
theorem t46 (r0:R 0 1) (r4:R 0 5) (r9:R 2 3) (r10:R 2 4) (r14:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  have b6:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r6 => f0x18001 h r0 r4 r6 r9 r10 r14)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x102 h b1 b2 b5 b6)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x21041 h r0 r4 r5 r9 r12 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x204 h b2 b3 b6 b7)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9873 h r0 r4 r7 r9 r10 r13)
  exact f1x12356 h b2 b6 b12 b13
theorem t45 (r0:R 0 1) (r9:R 2 3) (r14:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x30 h b1 b2 b3 b4)
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t46 h r0 r4 r9 r10 r14 b1 b2 b3
  · exact t47 h r0 r4 r9 r14 b1 b2 b3 b10
end A5.App.FQuadSix
