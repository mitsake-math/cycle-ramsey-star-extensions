import A5AppQuadSevenT130
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t466 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t467 h r0 r1 r7 r12 r13 r14 r15 r16 r17 b11
  · exact t490 h r0 r1 r12 r13 r14 r15 r16 r17 b7 b11
theorem t465 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t466 h r0 r1 r12 r13 r14 r15 r16 r17 b11
  · exact t503 h r0 r1 r12 r14 r15 r16 r17 b11 b13
theorem t464 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t465 h r0 r1 r12 r14 r15 r16 r17 b11
  · exact t516 h r0 r1 r12 r14 r15 r16 b11 b17
theorem t463 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t464 h r0 r1 r12 r14 r15 r16 b11
  · exact t533 h r0 r12 r14 r15 r16 b1 b11
theorem t462 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t463 h r0 r12 r14 r15 r16 b11
  · exact t570 h r0 r12 r14 r16 b11 b15
theorem t461 (r0:R 0 1) (r12:R 2 4) (r16:R 3 5) (b11:B 2 3) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t462 h r0 r12 r14 r16 b11
  · exact t613 h r0 r12 r16 b11 b14
theorem t460 (r0:R 0 1) (r12:R 2 4) (b11:B 2 3) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t461 h r0 r12 r16 b11
  · exact t674 h r0 r12 b11 b16
theorem t459 (r0:R 0 1) (b11:B 2 3) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t460 h r0 r12 b11
  · exact t773 h r0 b11 b12
theorem t458 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b3:B 0 4) (b8:B 1 4) (b13:B 2 5) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x270346 h b1 b3 b13 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t457 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x176673 h r0 r5 r9 r12 r13 r15 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x46628 h r2 r5 r9 r10 r12 r13 r15)
  exact f1x655372 h b2 b3 b17 b19
theorem t456 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r11:R 2 3) (b3:B 0 4) (b8:B 1 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1312000 h b8 b10 b18 b20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1573632 h b8 b9 b19 b20)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x819464 h b3 b8 b15 b18 b19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x790792 h b3 b8 b12 b18 b19)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t457 h r0 r4 r5 r9 r10 r11 r12 r13 r15 b3 b8 b18 b19 b20
  · exact t458 h r0 r4 r5 r9 r10 r11 r12 r15 b3 b8 b13 b18 b19 b20
theorem t455 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (b3:B 0 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1331200 h b12 b14 b18 b20)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1585152 h b12 b13 b19 b20)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x823304 h b3 b12 b15 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x188689 h r0 r4 r8 r13 r14 r15 r17)
  exact f1x983040 h b16 b17 b18 b19
end A5.App.FQuadSeven
