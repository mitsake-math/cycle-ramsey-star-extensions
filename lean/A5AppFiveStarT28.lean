import A5AppFiveStarT27
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t174 (r0:R 0 1) (r12:R 2 4) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t175 h r0 r12 r13 b11 b15
  · exact t194 h r0 r12 b11 b13 b15
theorem t173 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x733184 h r12 r13 r16 r17 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x164129 h r0 r5 r8 r15 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x197153 h r0 r5 r9 r16 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x169024 h r6 r10 r12 r15 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331968 h r6 r7 r12 r16 r18)
  exact f1x787968 h b9 b10 b18 b19
theorem t172 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x36933 h r0 r2 r6 r12 r15)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x98825 h r0 r3 r9 r15 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295429 h r0 r2 r9 r15 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x45696 h r7 r9 r12 r13 r15)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540682 h b1 b3 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x655621 h r0 r2 r8 r17 r19)
  exact f1x147648 h b6 b7 b14 b17
theorem t171 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) (b14:B 2 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t172 h r0 r2 r12 r15 r16 b1 b4 b11 b14
  · exact t173 h r0 r12 r15 r16 b1 b2 b4 b11 b14
theorem t170 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b11:B 2 3) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x98825 h r0 r3 r9 r15 r16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x20769 h r0 r5 r8 r12 r14)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x54400 h r7 r10 r12 r14 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x284160 h r9 r10 r12 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x624128 h r9 r10 r15 r16 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t169 (r0:R 0 1) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x36933 h r0 r2 r6 r12 r15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x102976 h r6 r9 r12 r15 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331968 h r6 r7 r12 r16 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573632 h r6 r7 r14 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x54400 h r7 r10 r12 r14 r15)
  exact f1x787968 h b9 b10 b18 b19
theorem t168 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t169 h r0 r6 r12 r14 r15 r16 b1 b4 b11
  · exact t170 h r0 r12 r14 r15 r16 b1 b4 b6 b11
theorem t167 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b4:B 0 5) (b11:B 2 3) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t168 h r0 r12 r14 r15 r16 b1 b4 b11
  · exact t171 h r0 r12 r15 r16 b1 b4 b11 b14
theorem t166 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295429 h r0 r2 r9 r15 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x33556 h r2 r4 r8 r9 r15)
  exact f1x270656 h b6 b8 b13 b18
theorem t165 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b17:B 3 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x36933 h r0 r2 r6 r12 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266321 h r0 r4 r6 r12 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x4696 h r3 r4 r6 r9 r12)
  exact f1x270346 h b1 b3 b13 b18
theorem t164 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b17:B 3 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t165 h r0 r4 r5 r6 r9 r12 r15 b1 b7 b11 b13 b17
  · exact t166 h r0 r4 r5 r9 r12 r15 b1 b6 b7 b11 b13 b17
theorem t163 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295057 h r0 r4 r7 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x557217 h r0 r5 r7 r15 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x33432 h r3 r4 r7 r9 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x33960 h r3 r5 r7 r10 r15)
  exact f1x787968 h b9 b10 b18 b19
end A5.App.FFiveStar
