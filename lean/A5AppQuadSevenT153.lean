import A5AppQuadSevenT152
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t202 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (r20:R 5 6) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  exact f1x655372 h b2 b3 b17 b19
theorem t201 (r0:R 0 1) (r2:R 0 3) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1329413 h r0 r2 r8 r11 r14 r18 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  exact f1x655744 h b7 b8 b17 b19
theorem t200 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t201 h r0 r2 r11 r14 r15 r18 r20 b5 b10 b17 b19
  · exact t202 h r0 r11 r14 r15 r18 r20 b2 b5 b10 b17 b19
theorem t199 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t200 h r0 r11 r14 r15 r18 r20 b5 b10 b17 b19
  · exact t203 h r0 r11 r14 r18 r20 b5 b10 b15 b17 b19
theorem t198 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1329413 h r0 r2 r8 r11 r14 r18 r20)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t197 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x529472 h b6 b10 b12 b19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x414213 h r0 r2 r9 r12 r14 r17 r18)
  exact f1x1984 h b6 b7 b8 b9 b10
theorem t196 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t197 h r0 r3 r11 r14 r17 r18 r20 b5 b10 b19
  · exact t198 h r0 r11 r14 r17 r18 r20 b3 b5 b10 b19
theorem t195 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t196 h r0 r11 r14 r17 r18 r20 b5 b10 b19
  · exact t199 h r0 r11 r14 r18 r20 b5 b10 b17 b19
theorem t194 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t195 h r0 r11 r14 r18 r20 b5 b10 b19
  · exact t204 h r0 r11 r14 r18 b5 b10 b19 b20
theorem t193 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1114148 h b2 b5 b16 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x805381 h r0 r2 r9 r11 r14 r18 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t192 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x805009 h r0 r4 r7 r11 r14 r18 r19)
  exact f1x1179668 h b2 b4 b17 b20
theorem t191 (r0:R 0 1) (r2:R 0 3) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x805381 h r0 r2 r9 r11 r14 r18 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x1180288 h b7 b9 b17 b20
end A5.App.FQuadSeven
