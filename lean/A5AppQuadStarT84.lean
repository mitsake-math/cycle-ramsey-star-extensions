import A5AppQuadStarT83
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t182 (r4:R 0 5) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t183 h r4 r9 r10 r11 r16 r17 r19 b6 b12 b13 b14
  · exact t186 h r4 r9 r10 r11 r16 r19 b6 b12 b13 b14 b17
theorem t181 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t182 h r4 r9 r10 r11 r16 r19 b6 b12 b13 b14
  · exact t187 h r4 r10 r11 r16 r19 b6 b9 b12 b13 b14
theorem t180 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t181 h r4 r10 r11 r16 r19 b6 b12 b13 b14
  · exact t190 h r4 r10 r11 r16 b6 b12 b13 b14 b19
theorem t179 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x7460 h r2 r5 r8 r10 r11 r12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x99632 h r4 r5 r8 r10 r15 r16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x811008 h b13 b14 b18 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x399408 h r4 r5 r11 r12 r17 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x264594 h r1 r4 r7 r8 r11 r18)
  exact f1x147648 h b6 b7 b14 b17
theorem t178 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r19:R 4 6) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x596016 h r4 r5 r11 r12 r16 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x597504 h r9 r10 r11 r12 r16 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x16481 h b0 b5 b6 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x531461 h r0 r2 r10 r11 r12 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x623633 h r0 r4 r10 r15 r16 r19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270656 h b6 b8 b13 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x268433 h r0 r4 r7 r11 r12 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x919570 h r1 r4 r11 r17 r18 r19)
  exact f1x147648 h b6 b7 b14 b17
theorem t177 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t178 h r4 r10 r11 r12 r16 r19 b6 b13 b14
  · exact t179 h r4 r10 r11 r12 r16 b6 b13 b14 b19
theorem t176 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b6:B 1 2) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t177 h r4 r10 r11 r12 r16 b6 b13 b14
  · exact t180 h r4 r10 r11 r16 b6 b12 b13 b14
theorem t175 (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270346 h b1 b3 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x855104 h r6 r10 r11 r16 r18 r19)
  exact f1x540682 h b1 b3 b14 b19
theorem t174 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b1:B 0 2) (b5:B 0 6) (b8:B 1 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x524577 h b0 b5 b8 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x329801 h r0 r3 r6 r11 r16 r18)
  exact f1x811008 h b13 b14 b18 b19
theorem t173 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b5:B 0 6) (b8:B 1 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x527436 h r2 r3 r6 r10 r11 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x855104 h r6 r10 r11 r16 r18 r19)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4355 h b0 b1 b8 b12)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x725568 h r6 r9 r12 r16 r17 r19)
  exact f1x8707 h b0 b1 b9 b13
theorem t172 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b1:B 0 2) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x67928 h r3 r4 r6 r8 r11 r16)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t173 h r3 r4 r6 r10 r11 r16 r19 b1 b5 b8 b13 b14
  · exact t174 h r3 r4 r6 r10 r11 r16 b1 b5 b8 b13 b14 b19
theorem t171 (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b1:B 0 2) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t172 h r3 r4 r6 r10 r11 r16 b1 b5 b13 b14
  · exact t175 h r4 r6 r10 r11 r16 b1 b3 b5 b13 b14
end A5.App.FQuadStar
