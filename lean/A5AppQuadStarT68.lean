import A5AppQuadStarT67
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t374 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266452 h r2 r4 r6 r7 r12 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x6932 h r2 r4 r8 r9 r11 r12)
  exact f1x787968 h b9 b10 b18 b19
theorem t373 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (b5:B 0 6) (b10:B 1 6) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x70034 h r1 r4 r7 r8 r12 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x198144 h b9 b10 b16 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266886 h r1 r2 r7 r9 r12 r18)
  exact f1x983040 h b16 b17 b18 b19
theorem t372 (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x12692 h r2 r4 r7 r8 r12 r13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x20900 h r2 r5 r7 r8 r12 r14)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t373 h r1 r2 r4 r7 r8 r12 r14 b5 b10 b13 b17 b19
  · exact t374 h r2 r4 r7 r8 r12 r14 b1 b5 b10 b13 b17 b19
theorem t371 (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t372 h r2 r4 r7 r8 r12 r14 b10 b17 b19
  · exact t375 h r4 r7 r8 r12 r14 b2 b10 b17 b19
theorem t370 (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t371 h r4 r7 r8 r12 r14 b10 b17 b19
  · exact t378 h r4 r7 r12 r14 b8 b10 b17 b19
theorem t369 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (b10:B 1 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t370 h r4 r7 r12 r14 b10 b17 b19
  · exact t383 h r4 r7 r14 b10 b12 b17 b19
theorem t368 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264532 h r2 r4 r6 r8 r11 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x41300 h r2 r4 r6 r8 r13 r15)
  exact f1x270346 h b1 b3 b13 b18
theorem t367 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297041 h r0 r4 r6 r11 r15 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x43281 h r0 r4 r8 r11 r13 r15)
  exact f1x270346 h b1 b3 b13 b18
theorem t366 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x163880 h b3 b5 b15 b17)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t367 h r0 r4 r6 r7 r8 r11 r14 r15 r19 b1 b3 b5 b10 b17
  · exact t368 h r4 r6 r7 r8 r11 r14 r15 r19 b0 b1 b3 b5 b10 b17
theorem t365 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r19:R 4 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x540876 h r2 r3 r6 r7 r14 r19)
  exact f1x132101 h b0 b2 b10 b17
theorem t364 (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r19:R 4 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t365 h r3 r4 r6 r7 r11 r14 r19 b1 b5 b10 b17
  · exact t366 h r4 r6 r7 r11 r14 r19 b1 b3 b5 b10 b17
theorem t363 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r14:R 2 6) (r19:R 4 6) (b5:B 0 6) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x165120 h b8 b10 b15 b17)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x573571 h r0 r1 r7 r14 r15 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x638994 h r1 r4 r14 r15 r16 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x540876 h r2 r3 r6 r7 r14 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x581652 h r2 r4 r13 r14 r15 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x804884 h r2 r4 r11 r14 r18 r19)
  exact f1x270656 h b6 b8 b13 b18
end A5.App.FQuadStar
