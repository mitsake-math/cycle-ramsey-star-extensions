import A5AppQuadStarT29
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t830 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t831 h r0 r1 r5 r7 r8 r13 r15 b3 b4 b9 b16
  · exact t834 h r1 r5 r7 r8 r13 r15 b0 b3 b4 b9 b16
theorem t829 (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t830 h r1 r5 r7 r8 r13 r15 b3 b4 b9 b16
  · exact t835 h r5 r7 r8 r13 r15 b1 b3 b4 b9 b16
theorem t828 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x198144 h b9 b10 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x434210 h r1 r5 r13 r15 r17 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262417 h b0 b4 b8 b18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266816 h b6 b9 b12 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x530593 h r0 r5 r7 r11 r12 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t827 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x527498 h r1 r3 r7 r10 r11 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x38050 h r1 r5 r7 r10 r12 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x50314 h r1 r3 r7 r10 r14 r15)
  exact f1x540992 h b6 b8 b14 b19
theorem t826 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x99072 h b8 b9 b15 b16)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t827 h r1 r3 r5 r7 r10 r11 r13 r15 b4 b6 b8 b9 b16
  · exact t828 h r1 r3 r5 r7 r11 r13 r15 b4 b6 b8 b9 b10 b16
theorem t825 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x529472 h b6 b10 b12 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x135586 h r1 r5 r7 r8 r12 r17)
  exact f1x198144 h b9 b10 b16 b17
theorem t824 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x36130 h r1 r5 r8 r10 r11 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134410 h r1 r3 r8 r10 r11 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x7336 h r3 r5 r7 r10 r11 r12)
  exact f1x184320 h b12 b14 b15 b17
theorem t823 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x526754 h r1 r5 r7 r8 r11 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18856 h r3 r5 r7 r8 r11 r14)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t824 h r1 r3 r5 r7 r8 r10 r11 r13 b4 b6 b9 b14 b16 b19
  · exact t825 h r1 r3 r5 r7 r8 r11 r13 b4 b6 b9 b10 b14 b16 b19
theorem t822 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (b4:B 0 5) (b6:B 1 2) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t823 h r1 r3 r5 r7 r8 r11 r13 b4 b6 b9 b16
  · exact t826 h r1 r3 r5 r7 r11 r13 b4 b6 b8 b9 b16
theorem t821 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x66053 h b0 b2 b9 b16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x557282 h r1 r5 r6 r7 r15 r19)
  exact f1x67602 h b1 b4 b11 b16
theorem t820 (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x528612 h r2 r5 r6 r7 r12 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x540876 h r2 r3 r6 r7 r14 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x527436 h r2 r3 r6 r10 r11 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t819 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x198144 h b9 b10 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x271464 h r3 r5 r6 r10 r13 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x983040 h b16 b17 b18 b19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t820 h r2 r3 r5 r6 r7 r10 r13 r19 b4 b9 b16 b17 b18
  · exact t821 h r3 r5 r6 r7 r10 r13 r19 b2 b4 b9 b16 b17 b18
end A5.App.FQuadStar
