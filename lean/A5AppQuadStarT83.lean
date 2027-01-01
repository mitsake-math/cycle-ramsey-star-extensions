import A5AppQuadStarT82
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t194 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t195 h r4 r9 r10 r11 r18 b13 b16
  · exact t198 h r4 r10 r11 r18 b9 b13 b16
theorem t193 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t194 h r4 r10 r11 r18 b13 b16
  · exact t207 h r4 r10 r11 b13 b16 b18
theorem t192 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b5:B 0 6) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x16481 h b0 b5 b6 b14)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x329987 h r0 r1 r8 r11 r16 r18)
  exact f1x528418 h b1 b5 b12 b19
theorem t191 (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x328996 h r2 r5 r8 r10 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x99632 h r4 r5 r8 r10 r15 r16)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x264594 h r1 r4 r7 r8 r11 r18)
  exact f1x37056 h b6 b7 b12 b15
theorem t190 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x811008 h b13 b14 b18 b19)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t191 h r4 r5 r8 r10 r11 r16 r18 b6 b12 b13 b14 b19
  · exact t192 h r4 r8 r10 r11 r16 r18 b5 b6 b12 b13 b14 b19
theorem t189 (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197912 h r3 r4 r8 r10 r16 r17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x591000 h r3 r4 r7 r10 r16 r19)
  exact f1x147648 h b6 b7 b14 b17
theorem t188 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x721169 h r0 r4 r8 r16 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623633 h r0 r4 r10 r15 r16 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t187 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x13056 h b8 b9 b12 b13)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t188 h r0 r4 r8 r10 r11 r16 r18 r19 b6 b9 b12 b13 b14
  · exact t189 h r4 r8 r10 r11 r16 r18 r19 b0 b6 b9 b12 b13 b14
theorem t186 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x147648 h b6 b7 b14 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4169 h b0 b3 b6 b12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623633 h r0 r4 r10 r15 r16 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t185 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x4169 h b0 b3 b6 b12)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x721169 h r0 r4 r8 r16 r17 r19)
  exact f1x330 h b1 b3 b6 b8
theorem t184 (r3:R 0 4) (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x721417 h r0 r3 r9 r16 r17 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x591372 h r2 r3 r9 r10 r16 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x197912 h r3 r4 r8 r10 r16 r17)
  exact f1x4355 h b0 b1 b8 b12
theorem t183 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x134674 h r1 r4 r9 r10 r11 r17)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t184 h r3 r4 r9 r10 r11 r16 r17 r19 b1 b6 b12 b13 b14
  · exact t185 h r4 r9 r10 r11 r16 r17 r19 b1 b3 b6 b12 b13 b14
end A5.App.FQuadStar
