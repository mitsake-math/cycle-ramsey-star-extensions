import A5AppQuadStarT27
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t854 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x49508 h r2 r5 r6 r8 r14 r15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x18856 h r3 r5 r7 r8 r11 r14)
  exact f1x558208 h b7 b10 b15 b19
theorem t853 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x7460 h r2 r5 r8 r10 r11 r12)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x19724 h r2 r3 r8 r10 r11 r14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x35944 h r3 r5 r6 r10 r11 r15)
  exact f1x184320 h b12 b14 b15 b17
theorem t852 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133480 h r3 r5 r6 r8 r11 r17)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t853 h r2 r3 r5 r6 r8 r10 r11 b4 b9 b13 b17 b19
  · exact t854 h r2 r3 r5 r6 r8 r11 b4 b9 b10 b13 b17 b19
theorem t851 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x526692 h r2 r5 r6 r8 r11 r19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t852 h r2 r3 r5 r6 r8 r11 b4 b9 b13 b19
  · exact t855 h r2 r5 r6 r8 r11 b3 b4 b9 b13 b19
theorem t850 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t851 h r2 r5 r6 r8 r11 b4 b9 b13
  · exact t856 h r2 r5 r6 r8 b4 b9 b11 b13
theorem t849 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t850 h r2 r5 r6 r8 b4 b9 b13
  · exact t863 h r2 r5 r6 b4 b8 b9 b13
theorem t848 (r5:R 0 6) (r6:R 1 2) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t849 h r2 r5 r6 b4 b9 b13
  · exact t872 h r5 r6 b2 b4 b9 b13
theorem t847 (r5:R 0 6) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t848 h r5 r6 b4 b9 b13
  · exact t883 h r5 b4 b6 b9 b13
theorem t846 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r13:R 2 5) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x99072 h b8 b9 b15 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x319524 h r2 r5 r13 r14 r15 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x434210 h r1 r5 r13 r15 r17 r18)
  exact f1x147648 h b6 b7 b14 b17
theorem t845 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r13:R 2 5) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x794721 h r0 r5 r6 r13 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x287009 h r0 r5 r8 r13 r14 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t844 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164194 h r1 r5 r6 r8 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x49508 h r2 r5 r6 r8 r14 r15)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x19584 h b7 b10 b11 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x558150 h r1 r2 r6 r10 r15 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t843 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t844 h r0 r1 r2 r5 r6 r8 r13 r15 b4 b7 b9 b11 b16
  · exact t845 h r0 r1 r2 r5 r6 r8 r13 b4 b7 b9 b11 b15 b16
end A5.App.FQuadStar
