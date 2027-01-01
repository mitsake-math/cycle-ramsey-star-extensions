import A5AppQuadSevenT93
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t910 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1638726 h r1 r2 r6 r8 r16 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1606214 h r1 r2 r6 r9 r15 r19 r20)
  exact f1x13056 h b8 b9 b12 b13
theorem t909 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t910 h r0 r1 r2 r6 r15 r16 r19 r20 b11 b12 b13 b14
  · exact t911 h r0 r1 r6 r15 r16 r19 r20 b2 b11 b12 b13 b14
theorem t908 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t909 h r0 r1 r6 r15 r16 r19 r20 b11 b12 b13 b14
  · exact t912 h r0 r1 r6 r15 r16 r20 b11 b12 b13 b14 b19
theorem t907 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t908 h r0 r1 r6 r15 r16 r20 b11 b12 b13 b14
  · exact t915 h r0 r1 r6 r15 r20 b11 b12 b13 b14 b16
theorem t906 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t907 h r0 r1 r6 r15 r20 b11 b12 b13 b14
  · exact t918 h r0 r1 r6 r15 b11 b12 b13 b14 b20
theorem t905 (r0:R 0 1) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x30784 h b6 b11 b12 b13 b14)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x30722 h b1 b11 b12 b13 b14)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t906 h r0 r1 r6 r15 b11 b12 b13 b14
  · exact t921 h r0 r1 r6 b11 b12 b13 b14 b15
theorem t904 (r0:R 0 1) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x36870 h b1 b2 b12 b15)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x14402 h b1 b6 b11 b12 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t903 (r0:R 0 1) (r1:R 0 2) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x35136 h b6 b8 b11 b15)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x37056 h b6 b7 b12 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x661504 h b11 b12 b17 b19
theorem t902 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x166020 h b2 b7 b11 b15 b17
theorem t901 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  exact f1x561416 h b3 b8 b12 b15 b19
theorem t900 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t901 h r0 r1 r6 r14 r16 r17 r18 b11 b12 b13 b15
  · exact t902 h r0 r1 r6 r14 r16 r18 b11 b12 b13 b15 b17
theorem t899 (r0:R 0 1) (r1:R 0 2) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t900 h r0 r1 r6 r14 r16 r18 b11 b12 b13 b15
  · exact t903 h r0 r1 r14 r16 r18 b6 b11 b12 b13 b15
end A5.App.FQuadSeven
