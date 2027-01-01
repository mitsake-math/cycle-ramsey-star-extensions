import A5AppQuadSevenT165
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t46 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x198144 h b9 b10 b16 b17)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t45 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t46 h r0 r2 r5 r6 r7 r11 r18 r19 b15 b16 b17
  · exact t47 h r0 r2 r5 r6 r7 r11 r18 b15 b16 b17 b19
theorem t44 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t45 h r0 r2 r5 r6 r7 r11 r18 b15 b16 b17
  · exact t48 h r0 r2 r5 r6 r11 r18 b7 b15 b16 b17
theorem t43 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t44 h r0 r2 r5 r6 r11 r18 b15 b16 b17
  · exact t51 h r0 r5 r6 r11 r18 b2 b15 b16 b17
theorem t42 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b8:B 1 4) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x655744 h b7 b8 b17 b19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x165120 h b8 b10 b15 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x330856 h r3 r5 r6 r10 r11 r16 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x332900 h r2 r5 r6 r10 r12 r16 r18)
  exact f1x561416 h b3 b8 b12 b15 b19
theorem t41 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x346401 h r0 r5 r8 r11 r14 r16 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x184320 h b12 b14 b15 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1721344 h b10 b14 b17 b19 b20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x332900 h r2 r5 r6 r10 r12 r16 r18)
  exact f1x147462 h b1 b2 b14 b17
theorem t40 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x854113 h r0 r5 r6 r11 r16 r18 r19)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t41 h r0 r5 r6 r8 r11 r16 r18 b15 b17 b19
  · exact t42 h r0 r5 r6 r11 r16 r18 b8 b15 b17 b19
theorem t39 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t40 h r0 r5 r6 r11 r16 r18 b15 b17
  · exact t43 h r0 r5 r6 r11 r18 b15 b16 b17
theorem t38 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1721344 h b10 b14 b17 b19 b20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x298096 h r4 r5 r6 r10 r11 r15 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1064978 h b1 b4 b14 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1179668 h b2 b4 b17 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x304228 h r2 r5 r6 r10 r13 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1572888 h b3 b4 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x330856 h r3 r5 r6 r10 r11 r16 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t37 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1180288 h b7 b9 b17 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x311536 h r4 r5 r6 r7 r14 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1179668 h b2 b4 b17 b20)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1572888 h b3 b4 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x344296 h r3 r5 r6 r7 r14 r16 r18)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t36 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t37 h r0 r5 r6 r11 r14 r15 r18 b17 b19 b20
  · exact t38 h r0 r5 r6 r11 r15 r18 b14 b17 b19 b20
theorem t35 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b9:B 1 5) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1180288 h b7 b9 b17 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x198144 h b9 b10 b16 b17)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x298096 h r4 r5 r6 r10 r11 r15 r18)
  exact f1x1122832 h b4 b9 b13 b16 b20
end A5.App.FQuadSeven
