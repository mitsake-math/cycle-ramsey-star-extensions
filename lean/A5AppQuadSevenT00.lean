import A5AppQuadSevenC10
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t2038 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x534960 h r4 r5 r7 r8 r11 r13 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x143792 h r4 r5 r7 r8 r12 r13 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t2037 (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t2036 (r4:R 0 5) (r5:R 0 6) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198 h b1 b2 b6 b7)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t2037 h r4 r5 r7 r8 r9 r11 r12 b0 b1 b2 b3 b6
  · exact t2038 h r4 r5 r7 r8 r11 r12 b0 b1 b2 b3 b6 b9
theorem t2035 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x138032 h r4 r5 r8 r9 r11 r12 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t2034 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x594160 h r4 r5 r6 r7 r12 r16 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x86448 h r4 r5 r7 r8 r12 r14 r16)
  exact f1x540682 h b1 b3 b14 b19
theorem t2033 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b15:B 3 4) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x32905 h b0 b3 b7 b15)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x34826 h b1 b3 b11 b15)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t2034 h r4 r5 r6 r7 r8 r11 r12 r16 b0 b1 b2 b3 b15
  · exact t2035 h r4 r5 r6 r7 r8 r11 r12 b0 b1 b2 b3 b15 b16
theorem t2032 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172400 h r4 r5 r6 r8 r13 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x132101 h b0 b2 b10 b17
theorem t2031 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52016 h r4 r5 r8 r9 r11 r14 r15)
  exact f1x540682 h b1 b3 b14 b19
theorem t2030 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x396 h b2 b3 b7 b8)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t2031 h r4 r5 r6 r8 r9 r11 r15 b0 b1 b2 b3 b7
  · exact t2032 h r4 r5 r6 r8 r11 r15 b0 b1 b2 b3 b7 b9
theorem t2029 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x8707 h b0 b1 b9 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x559728 h r4 r5 r6 r9 r11 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x52016 h r4 r5 r8 r9 r11 r14 r15)
  exact f1x540682 h b1 b3 b14 b19
theorem t2028 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b12:B 2 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x172400 h r4 r5 r6 r8 r13 r15 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t2027 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x6156 h b2 b3 b11 b12)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t2028 h r4 r5 r6 r7 r8 r11 r13 r15 b0 b1 b2 b3 b12
  · exact t2029 h r4 r5 r6 r7 r8 r11 r15 b0 b1 b2 b3 b12 b13
end A5.App.FQuadSeven
