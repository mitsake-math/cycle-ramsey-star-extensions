import A5AppFiveStarT24
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t210 (r0:R 0 1) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t211 h r0 r15 r16 b11 b12
  · exact t230 h r0 r15 b11 b12 b16
theorem t209 (r0:R 0 1) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t210 h r0 r15 b11 b12
  · exact t245 h r0 b11 b12 b15
theorem t208 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r12:R 2 4) (r18:R 4 5) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x35136 h b6 b8 b11 b15)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x20769 h r0 r5 r8 r12 r14)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x327941 h r0 r2 r8 r16 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t207 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r12:R 2 4) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x266321 h r0 r4 r6 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x528481 h r0 r5 r6 r12 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x5224 h r3 r5 r6 r10 r12)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x327817 h r0 r3 r7 r16 r18)
  exact f1x558208 h b7 b10 b15 b19
theorem t206 (r0:R 0 1) (r12:R 2 4) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t207 h r0 r3 r5 r6 r12 r18 b1 b11 b13 b15 b17
  · exact t208 h r0 r3 r5 r12 r18 b1 b6 b11 b13 b15 b17
theorem t205 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r18:R 4 5) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x266321 h r0 r4 r6 r12 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x331968 h r6 r7 r12 r16 r18)
  exact f1x99072 h b8 b9 b15 b16
theorem t204 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r18:R 4 5) (b9:B 1 5) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x4486 h r1 r2 r7 r8 r12)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x10260 h b2 b4 b11 b13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x266321 h r0 r4 r6 r12 r18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x327817 h r0 r3 r7 r16 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x540931 h r0 r1 r8 r14 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x529411 h r0 r1 r10 r12 r19)
  exact f1x134208 h b6 b10 b11 b17
theorem t203 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x266755 h r0 r1 r9 r12 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t204 h r0 r1 r7 r8 r12 r18 b9 b11 b13 b15 b17
  · exact t205 h r0 r1 r7 r12 r18 b8 b9 b11 b13 b15 b17
theorem t202 (r0:R 0 1) (r12:R 2 4) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t203 h r0 r1 r12 r18 b11 b13 b15 b17
  · exact t206 h r0 r12 r18 b1 b11 b13 b15 b17
theorem t201 (r0:R 0 1) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x10260 h b2 b4 b11 b13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x266321 h r0 r4 r6 r12 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x787473 h r0 r4 r10 r18 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x786977 h r0 r5 r9 r18 r19)
  exact f1x26112 h b9 b10 b13 b14
theorem t200 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x655621 h r0 r2 r8 r17 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x659462 h r1 r2 r12 r17 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x917524 h r2 r4 r17 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x655497 h r0 r3 r7 r17 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x852004 h r2 r5 r16 r18 r19)
  exact f1x24624 h b4 b5 b13 b14
theorem t199 (r0:R 0 1) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x575488 h b11 b14 b15 b19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t200 h r0 r2 r12 r17 r18 r19 b11 b13 b14 b15
  · exact t201 h r0 r12 r17 r18 r19 b2 b11 b13 b14 b15
end A5.App.FFiveStar
