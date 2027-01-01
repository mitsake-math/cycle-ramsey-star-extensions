import A5AppQuadSevenT159
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t118 (r0:R 0 1) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x797701 h r0 r2 r10 r11 r13 r18 r19)
  exact f1x540992 h b6 b8 b14 b19
theorem t117 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1346563 h r0 r1 r10 r11 r15 r18 r20)
  exact f1x1180288 h b7 b9 b17 b20
theorem t116 (r0:R 0 1) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x13056 h b8 b9 b12 b13)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t117 h r0 r1 r5 r10 r11 r13 r15 r18 b6 b7 b8 b9 b12
  · exact t118 h r0 r5 r10 r11 r13 r15 r18 b1 b6 b7 b8 b9 b12
theorem t115 (r0:R 0 1) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b2:B 0 3) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1346563 h r0 r1 r10 r11 r15 r18 r20)
  exact f1x1180288 h b7 b9 b17 b20
theorem t114 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x797701 h r0 r2 r10 r11 r13 r18 r19)
  exact f1x540992 h b6 b8 b14 b19
theorem t113 (r0:R 0 1) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73920 h b6 b7 b13 b16)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x99072 h b8 b9 b15 b16)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t114 h r0 r2 r5 r10 r11 r12 r13 r15 r18 b6 b7 b8 b9 b16
  · exact t115 h r0 r5 r10 r11 r12 r13 r15 r18 b2 b6 b7 b8 b9 b16
theorem t112 (r0:R 0 1) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317893 h r0 r2 r10 r11 r12 r18 r20)
  exact f1x1065536 h b6 b9 b14 b20
theorem t111 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x463875 h r0 r1 r10 r12 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x855043 h r0 r1 r10 r11 r16 r18 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t110 (r0:R 0 1) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t111 h r0 r1 r5 r10 r11 r12 r16 r18 b6 b7 b8 b9
  · exact t112 h r0 r5 r10 r11 r12 r16 r18 b1 b6 b7 b8 b9
theorem t109 (r0:R 0 1) (r5:R 0 6) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t110 h r0 r5 r10 r11 r12 r16 r18 b6 b7 b8 b9
  · exact t113 h r0 r5 r10 r11 r12 r18 b6 b7 b8 b9 b16
theorem t108 (r0:R 0 1) (r5:R 0 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1984 h b6 b7 b8 b9 b10)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t109 h r0 r5 r10 r11 r12 r18 b6 b7 b8 b9
  · exact t116 h r0 r5 r10 r11 r18 b6 b7 b8 b9 b12
theorem t107 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x529472 h b6 b10 b12 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  exact f1x655744 h b7 b8 b17 b19
end A5.App.FQuadSeven
