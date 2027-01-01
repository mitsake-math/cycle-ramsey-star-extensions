import A5AppQuadStarT46
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t626 (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x78085 h r0 r2 r8 r12 r13 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x590628 h r2 r5 r8 r9 r16 r19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t627 h r2 r3 r5 r8 r9 r12 r13 r16 b0 b1 b4 b18 b19
  · exact t628 h r2 r5 r8 r9 r12 r13 r16 b0 b1 b3 b4 b18 b19
theorem t625 (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t626 h r2 r5 r8 r9 r12 r13 r16 b1 b4 b18
  · exact t629 h r5 r8 r9 r12 r13 r16 b1 b2 b4 b18
theorem t624 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x70406 h r1 r2 r8 r9 r12 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41734 h r1 r2 r8 r9 r13 r15)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x661504 h b11 b12 b17 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x69154 h r1 r5 r9 r10 r11 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x525321 h b0 b3 b10 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x84513 h r0 r5 r9 r11 r14 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t623 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x70406 h r1 r2 r8 r9 r12 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x210176 h r8 r10 r12 r13 r16 r17)
  exact f1x525321 h b0 b3 b10 b19
theorem t622 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x106755 h r0 r1 r8 r13 r15 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x141857 h r0 r5 r9 r11 r13 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x213507 h r0 r1 r9 r14 r16 r17)
  exact f1x575488 h b11 b14 b15 b19
theorem t621 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x197218 h r1 r5 r6 r9 r16 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x139938 h r1 r5 r7 r9 r13 r17)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t622 h r0 r1 r5 r8 r9 r13 r16 r17 b3 b4 b6 b7 b18 b19
  · exact t623 h r1 r5 r8 r9 r13 r16 r17 b0 b3 b4 b6 b7 b18 b19
theorem t620 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t621 h r1 r5 r8 r9 r13 r16 r17 b3 b4 b18 b19
  · exact t624 h r1 r5 r8 r9 r13 r16 b3 b4 b17 b18 b19
theorem t619 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x68362 h r1 r3 r8 r9 r11 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x74122 h r1 r3 r7 r8 r13 r16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25384 h r3 r5 r8 r9 r13 r14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197416 h r3 r5 r8 r9 r16 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x147648 h b6 b7 b14 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x98890 h r1 r3 r6 r9 r15 r16)
  exact f1x575488 h b11 b14 b15 b19
theorem t618 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x533282 h r1 r5 r8 r9 r13 r19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t619 h r1 r3 r5 r8 r9 r13 r16 b4 b18 b19
  · exact t620 h r1 r5 r8 r9 r13 r16 b3 b4 b18 b19
theorem t617 (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t618 h r1 r5 r8 r9 r13 r16 b4 b18
  · exact t625 h r5 r8 r9 r13 r16 b1 b4 b18
theorem t616 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b18:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t617 h r5 r8 r9 r13 r16 b4 b18
  · exact t632 h r5 r9 r13 r16 b4 b8 b18
theorem t615 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x805504 h r7 r9 r11 r14 r18 r19)
  exact f1x198 h b1 b2 b6 b7
end A5.App.FQuadStar
