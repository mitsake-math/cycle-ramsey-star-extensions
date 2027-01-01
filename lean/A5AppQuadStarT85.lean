import A5AppQuadStarT84
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t170 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x529938 h r1 r4 r9 r10 r12 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262665 h b0 b3 b9 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x102481 h r0 r4 r6 r12 r15 r16)
  exact f1x163880 h b3 b5 b15 b17
theorem t169 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r19:R 4 6) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x67928 h r3 r4 r6 r8 r11 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x527498 h r1 r3 r7 r10 r11 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x527436 h r2 r3 r6 r10 r11 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x560131 h r0 r1 r10 r11 r15 r19)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x72201 h r0 r3 r9 r11 r12 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t168 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x811008 h b13 b14 b18 b19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t169 h r1 r3 r4 r6 r10 r11 r16 r19 b5 b13 b14 b17 b18
  · exact t170 h r1 r4 r6 r10 r11 r16 r19 b3 b5 b13 b14 b17 b18
theorem t167 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b5:B 0 6) (b8:B 1 4) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x524577 h b0 b5 b8 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x297041 h r0 r4 r6 r11 r15 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x329801 h r0 r3 r6 r11 r16 r18)
  exact f1x163880 h b3 b5 b15 b17
theorem t166 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x98642 h r1 r4 r6 r8 r15 r16)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x328006 h r1 r2 r6 r8 r16 r18)
  exact f1x557092 h b2 b5 b15 b19
theorem t165 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787538 h r1 r4 r6 r10 r18 r19)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t166 h r1 r4 r6 r8 r10 r11 r16 r18 b5 b13 b14 b17 b19
  · exact t167 h r1 r4 r6 r10 r11 r16 r18 b5 b8 b13 b14 b17 b19
theorem t164 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b5:B 0 6) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197714 h r1 r4 r6 r10 r16 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t165 h r1 r4 r6 r10 r11 r16 r18 b5 b13 b14 b17
  · exact t168 h r1 r4 r6 r10 r11 r16 b5 b13 b14 b17 b18
theorem t163 (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x68720 h r4 r5 r6 r10 r11 r16)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t164 h r1 r4 r6 r10 r11 r16 b5 b13 b14
  · exact t171 h r4 r6 r10 r11 r16 b1 b5 b13 b14
theorem t162 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t163 h r4 r6 r10 r11 r16 b13 b14
  · exact t176 h r4 r10 r11 r16 b6 b13 b14
theorem t161 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x217112 h r3 r4 r12 r14 r16 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x608280 h r3 r4 r11 r14 r16 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t160 (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x131233 h b0 b5 b7 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x197714 h r1 r4 r6 r10 r16 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x919570 h r1 r4 r11 r17 r18 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t159 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x68720 h r4 r5 r6 r10 r11 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x854050 h r1 r5 r11 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x462882 h r1 r5 r12 r16 r17 r18)
  exact f1x655744 h b7 b8 b17 b19
end A5.App.FQuadStar
