import A5AppQuadStarT23
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t902 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t903 h r0 r1 r2 r3 r9 b4 b5
  · exact t930 h r0 r1 r2 r3 b4 b5 b9
theorem t901 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t902 h r0 r1 r2 r3 b4 b5
  · exact t957 h r0 r1 r2 b3 b4 b5
theorem t900 (r0:R 0 1) (r1:R 0 2) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t901 h r0 r1 r2 b4 b5
  · exact t980 h r0 r1 b2 b4 b5
theorem t899 (r0:R 0 1) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t900 h r0 r1 b4 b5
  · exact t1017 h r0 b1 b4 b5
theorem t898 (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t899 h r0 b4 b5
  · exact t1086 h b0 b4 b5
theorem t897 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r11:R 2 3) (r16:R 3 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270656 h b6 b8 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x854050 h r1 r5 r11 r16 r18 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x346152 h r3 r5 r11 r14 r16 r18)
  exact f1x540992 h b6 b8 b14 b19
theorem t896 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266816 h b6 b9 b12 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x137505 h r0 r5 r8 r11 r12 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x7460 h r2 r5 r8 r10 r11 r12)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x147648 h b6 b7 b14 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x51489 h r0 r5 r8 r11 r14 r15)
  exact f1x295552 h b7 b9 b15 b18
theorem t895 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t896 h r0 r1 r2 r5 r8 r11 r16 b4 b6 b7 b9 b13
  · exact t897 h r0 r1 r2 r5 r11 r16 b4 b6 b7 b8 b9 b13
theorem t894 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x852129 h r0 r5 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x459041 h r0 r5 r8 r16 r17 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t893 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x329987 h r0 r1 r8 r11 r16 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x526754 h r1 r5 r7 r8 r11 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18856 h r3 r5 r7 r8 r11 r14)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x529472 h b6 b10 b12 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x36130 h r1 r5 r8 r10 r11 r15)
  exact f1x110592 h b12 b13 b15 b16
theorem t892 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x13056 h b8 b9 b12 b13)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t893 h r0 r1 r3 r5 r7 r8 r11 r18 b4 b6 b9 b12 b13
  · exact t894 h r0 r1 r3 r5 r7 r8 r18 b4 b6 b9 b11 b12 b13
theorem t891 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270656 h b6 b8 b13 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x530593 h r0 r5 r7 r11 r12 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x7336 h r3 r5 r7 r10 r11 r12)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x540992 h b6 b8 b14 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x53409 h r0 r5 r7 r12 r14 r15)
  exact f1x99072 h b8 b9 b15 b16
end A5.App.FQuadStar
