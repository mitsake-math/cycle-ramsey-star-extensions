import A5AppQuadStarT24
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t890 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x20900 h r2 r5 r7 r8 r12 r14)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x134208 h b6 b10 b11 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x38050 h r1 r5 r7 r10 r12 r15)
  exact f1x305152 h b11 b13 b15 b18
theorem t889 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x20900 h r2 r5 r7 r8 r12 r14)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x18856 h r3 r5 r7 r8 r11 r14)
  exact f1x655372 h b2 b3 b17 b19
theorem t888 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x36130 h r1 r5 r8 r10 r11 r15)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x7460 h r2 r5 r8 r10 r11 r12)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x7336 h r3 r5 r7 r10 r11 r12)
  exact f1x655372 h b2 b3 b17 b19
theorem t887 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x530593 h r0 r5 r7 r11 r12 r19)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t888 h r0 r1 r5 r7 r8 r10 r11 r12 b4 b6 b9 b13 b17 b19
  · exact t889 h r0 r1 r5 r7 r8 r11 r12 b4 b6 b9 b10 b13 b17 b19
theorem t886 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x135586 h r1 r5 r7 r8 r12 r17)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t887 h r0 r1 r5 r7 r8 r11 r12 b4 b6 b9 b13 b17
  · exact t890 h r0 r1 r5 r7 r8 r12 b4 b6 b9 b11 b13 b17
theorem t885 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t886 h r0 r1 r5 r7 r8 r12 b4 b6 b9 b13
  · exact t891 h r0 r1 r5 r7 r12 b4 b6 b8 b9 b13
theorem t884 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t885 h r0 r1 r5 r7 r12 b4 b6 b9 b13
  · exact t892 h r0 r1 r5 r7 b4 b6 b9 b12 b13
theorem t883 (r5:R 0 6) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8273 h b0 b4 b6 b13)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t884 h r0 r1 r5 r7 b4 b6 b9 b13
  · exact t895 h r0 r1 r5 b4 b6 b7 b9 b13
theorem t882 (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x526754 h r1 r5 r7 r8 r11 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x135586 h r1 r5 r7 r8 r12 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t881 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x530593 h r0 r5 r7 r11 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x137505 h r0 r5 r8 r11 r12 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t880 (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t881 h r0 r5 r6 r7 r8 r11 r12 b2 b3 b4 b9 b13
  · exact t882 h r5 r6 r7 r8 r11 r12 b0 b2 b3 b4 b9 b13
theorem t879 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x526754 h r1 r5 r7 r8 r11 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133480 h r3 r5 r6 r8 r11 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18856 h r3 r5 r7 r8 r11 r14)
  exact f1x811008 h b13 b14 b18 b19
end A5.App.FQuadStar
