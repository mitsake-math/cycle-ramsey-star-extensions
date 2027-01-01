import A5AppQuadSevenT118
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t610 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x166020 h b2 b7 b11 b15 b17)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t611 h r0 r3 r7 r12 r14 r16 b2 b11 b15 b17
  · exact t612 h r0 r7 r12 r14 r16 b2 b3 b11 b15 b17
theorem t609 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x655744 h b7 b8 b17 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1642565 h r0 r2 r6 r12 r16 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  exact f1x1474560 h b15 b17 b18 b20
theorem t608 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1134853 h r0 r2 r8 r12 r14 r16 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1180288 h b7 b9 b17 b20)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x86820 h r2 r5 r8 r9 r12 r14 r16)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x606982 h r1 r2 r8 r9 r14 r16 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x87564 h r2 r3 r9 r10 r12 r14 r16)
  exact f1x558208 h b7 b10 b15 b19
theorem t607 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t608 h r0 r2 r8 r12 r14 r16 b7 b11 b15 b17
  · exact t609 h r0 r2 r12 r14 r16 b7 b8 b11 b15 b17
theorem t606 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x305152 h b11 b13 b15 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1474560 h b15 b17 b18 b20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1134853 h r0 r2 r8 r12 r14 r16 r20)
  exact f1x819464 h b3 b8 b15 b18 b19
theorem t605 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x349189 h r0 r2 r10 r12 r14 r16 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  exact f1x1704992 h b5 b10 b17 b19 b20
theorem t604 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t605 h r0 r2 r7 r12 r14 r16 r18 b11 b15 b17 b19
  · exact t606 h r0 r2 r7 r12 r14 r16 b11 b15 b17 b18 b19
theorem t603 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x133154 h b1 b5 b11 b17
theorem t602 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x602273 h r0 r5 r7 r12 r13 r16 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x614537 h r0 r3 r7 r13 r14 r16 r19)
  exact f1x163880 h b3 b5 b15 b17
theorem t601 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t602 h r0 r2 r7 r12 r13 r14 r16 r19 b11 b15 b17
  · exact t603 h r0 r2 r7 r12 r14 r16 r19 b11 b13 b15 b17
theorem t600 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t601 h r0 r2 r7 r12 r14 r16 r19 b11 b15 b17
  · exact t604 h r0 r2 r7 r12 r14 r16 b11 b15 b17 b19
theorem t599 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t600 h r0 r2 r7 r12 r14 r16 b11 b15 b17
  · exact t607 h r0 r2 r12 r14 r16 b7 b11 b15 b17
end A5.App.FQuadSeven
