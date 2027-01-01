import A5AppQuadStarT55
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t518 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x69848 h r3 r4 r6 r7 r12 r16)
  exact f1x262665 h b0 b3 b9 b18
theorem t517 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x26112 h b9 b10 b13 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x198144 h b9 b10 b16 b17)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t518 h r1 r2 r4 r6 r7 r12 r13 r15 r16 b0 b8 b9 b10 b14 b17
  · exact t519 h r1 r2 r4 r6 r12 r13 r15 r16 b0 b7 b8 b9 b10 b14 b17
theorem t516 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r9:R 1 5) (r15:R 3 4) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x37460 h r2 r4 r6 r9 r12 r15)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x21760 h b8 b10 b12 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x98642 h r1 r4 r6 r8 r15 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x35602 h r1 r4 r8 r9 r11 r15)
  exact f1x333824 h b11 b12 b16 b18
theorem t515 (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (b0:B 0 1) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x17411 h b0 b1 b10 b14)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t516 h r1 r2 r4 r6 r9 r15 b0 b10 b14 b17
  · exact t517 h r1 r2 r4 r6 r15 b0 b9 b10 b14 b17
theorem t514 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r15:R 3 4) (r19:R 4 6) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x557744 h r4 r5 r7 r9 r15 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295122 h r1 r4 r6 r7 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x98642 h r1 r4 r6 r8 r15 r16)
  exact f1x333824 h b11 b12 b16 b18
theorem t513 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x41176 h r3 r4 r6 r7 r13 r15)
  exact f1x6156 h b2 b3 b11 b12
theorem t512 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x21760 h b8 b10 b12 b14)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t513 h r0 r4 r6 r7 r8 r13 r15 r19 b10 b11 b12 b14 b17
  · exact t514 h r0 r4 r6 r7 r8 r15 r19 b10 b11 b12 b13 b14 b17
theorem t511 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r15:R 3 4) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102481 h r0 r4 r6 r12 r15 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x45201 h r0 r4 r7 r12 r13 r15)
  exact f1x221184 h b13 b14 b16 b17
theorem t510 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t511 h r0 r4 r6 r7 r12 r15 b10 b11 b14 b17
  · exact t512 h r0 r4 r6 r7 r15 b10 b11 b12 b14 b17
theorem t509 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (b10:B 1 6) (b13:B 2 5) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x35416 h r3 r4 r6 r9 r11 r15)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x35602 h r1 r4 r8 r9 r11 r15)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x559201 h r0 r5 r6 r11 r15 r19)
  exact f1x811008 h b13 b14 b18 b19
theorem t508 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x43281 h r0 r4 r8 r11 r13 r15)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102481 h r0 r4 r6 r12 r15 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x45201 h r0 r4 r7 r12 r13 r15)
  exact f1x328064 h b7 b8 b16 b18
theorem t507 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (b10:B 1 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297041 h r0 r4 r6 r11 r15 r18)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t508 h r0 r4 r6 r11 r13 r15 b10 b14 b17 b18
  · exact t509 h r0 r4 r6 r11 r15 b10 b13 b14 b17 b18
end A5.App.FQuadStar
