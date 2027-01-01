import A5AppQuadStarT56
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t506 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t507 h r0 r4 r6 r11 r15 b10 b14 b17
  · exact t510 h r0 r4 r6 r15 b10 b11 b14 b17
theorem t505 (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t506 h r0 r4 r6 r15 b10 b14 b17
  · exact t515 h r4 r6 r15 b0 b10 b14 b17
theorem t504 (r4:R 0 5) (r6:R 1 2) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t505 h r4 r6 r15 b10 b14 b17
  · exact t520 h r4 r6 b10 b14 b15 b17
theorem t503 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (b3:B 0 4) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x133744 h r4 r5 r6 r9 r11 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x139504 h r4 r5 r6 r7 r13 r17)
  exact f1x26112 h b9 b10 b13 b14
theorem t502 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (b3:B 0 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264594 h r1 r4 r7 r8 r11 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x787968 h b9 b10 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x133744 h r4 r5 r6 r9 r11 r17)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x6932 h r2 r4 r8 r9 r11 r12)
  exact f1x327692 h b2 b3 b16 b18
theorem t501 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (b3:B 0 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x525321 h b0 b3 b10 b19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x540682 h b1 b3 b14 b19)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t502 h r0 r1 r4 r6 r7 r8 r11 r17 b3 b10 b14 b15 b19
  · exact t503 h r0 r1 r4 r6 r7 r11 r17 b3 b8 b10 b14 b15 b19
theorem t500 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x69848 h r3 r4 r6 r7 r12 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x6808 h r3 r4 r7 r9 r11 r12)
  exact f1x99072 h b8 b9 b15 b16
theorem t499 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67928 h r3 r4 r6 r8 r11 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x10648 h r3 r4 r7 r8 r11 r13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x133480 h r3 r5 r6 r8 r11 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264532 h r2 r4 r6 r8 r11 r18)
  exact f1x811008 h b13 b14 b18 b19
theorem t498 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t499 h r3 r4 r6 r7 r8 r11 r17 b10 b14 b15 b19
  · exact t500 h r3 r4 r6 r7 r11 r17 b8 b10 b14 b15 b19
theorem t497 (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x558208 h b7 b10 b15 b19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x575488 h b11 b14 b15 b19)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t498 h r3 r4 r6 r7 r11 r17 b10 b14 b15 b19
  · exact t501 h r4 r6 r7 r11 r17 b3 b10 b14 b15 b19
theorem t496 (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b0:B 0 1) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x17411 h b0 b1 b10 b14)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x176176 h r4 r5 r12 r13 r15 r17)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x525321 h b0 b3 b10 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x135400 h r3 r5 r6 r7 r12 r17)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x35416 h r3 r4 r6 r9 r11 r15)
  exact f1x26112 h b9 b10 b13 b14
theorem t495 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x37460 h r2 r4 r6 r9 r12 r15)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297041 h r0 r4 r6 r11 r15 r18)
  exact f1x328064 h b7 b8 b16 b18
end A5.App.FQuadStar
