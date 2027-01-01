import A5AppFiveStarT13
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t342 (r1:R 0 2) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t343 h r1 r7 r8 r11 r13 b0 b2 b4 b6
  · exact t344 h r1 r7 r11 r13 b0 b2 b4 b6 b8
theorem t341 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x132101 h b0 b2 b10 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x213010 h r1 r4 r14 r16 r17)
  exact f1x26112 h b9 b10 b13 b14
theorem t340 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x3234 h r1 r5 r7 r10 r11)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x531584 h r7 r10 r11 r12 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t339 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x102418 h r1 r4 r12 r15 r16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x78208 h r7 r8 r12 r13 r16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262665 h b0 b3 b9 b18)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t340 h r1 r4 r7 r8 r10 r11 r12 r16 r18 b0 b2 b3 b6 b9 b13 b15
  · exact t341 h r1 r4 r7 r8 r11 r12 r16 r18 b0 b2 b3 b6 b9 b10 b13 b15
theorem t338 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) (b9:B 1 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x2442 h r1 r3 r7 r8 r11)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x329738 h r1 r3 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x71704 h r3 r4 r11 r12 r16)
  exact f1x266816 h b6 b9 b12 b18
theorem t337 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x2706 h r1 r4 r7 r9 r11)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t338 h r1 r3 r4 r7 r11 r16 b0 b2 b6 b9
  · exact t339 h r1 r4 r7 r11 r16 b0 b2 b3 b6 b9
theorem t336 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) (b6:B 1 2) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2117 h b0 b2 b6 b11)
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t337 h r1 r4 r7 r11 b0 b2 b6
  · exact t342 h r1 r7 r11 b0 b2 b4 b6
theorem t335 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x330048 h r6 r8 r11 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331968 h r6 r7 r12 r16 r18)
  exact f1x6156 h b2 b3 b11 b12
theorem t334 (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x2442 h r1 r3 r7 r8 r11)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x262730 h r1 r3 r6 r9 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x525386 h r1 r3 r6 r10 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x17674 h r1 r3 r8 r10 r14)
  exact f1x575488 h b11 b14 b15 b19
theorem t333 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t334 h r1 r3 r6 r7 r8 r10 r18 b0 b2 b4 b15 b17
  · exact t335 h r1 r6 r7 r8 r10 r18 b0 b2 b3 b4 b15 b17
theorem t332 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x131298 h r1 r5 r6 r7 r17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x557092 h b2 b5 b15 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x657728 h r6 r8 r11 r17 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x659648 h r6 r7 r12 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x918144 h r7 r9 r17 r18 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x853120 h r7 r10 r16 r18 r19)
  exact f1x1584 h b4 b5 b9 b10
theorem t331 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t332 h r1 r6 r7 r8 r17 r18 b0 b2 b4 b15
  · exact t333 h r1 r6 r7 r8 r18 b0 b2 b4 b15 b17
end A5.App.FFiveStar
