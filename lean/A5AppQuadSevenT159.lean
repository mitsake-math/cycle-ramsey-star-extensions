import A5AppQuadSevenT158
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t130 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t131 h r0 r1 r2 r10 r11 r17 r18 b3 b4 b5
  · exact t134 h r0 r1 r10 r11 r17 r18 b2 b3 b4 b5
theorem t129 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b5:B 0 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x396562 h r1 r4 r8 r10 r11 r17 r18)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x20520 h b3 b5 b12 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x314385 h r0 r4 r10 r11 r14 r15 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x561416 h b3 b8 b12 b15 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x805009 h r0 r4 r7 r11 r14 r18 r19)
  exact f1x37056 h b6 b7 b12 b15
theorem t128 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t129 h r0 r1 r4 r10 r11 r17 r18 b3 b5
  · exact t130 h r0 r1 r10 r11 r17 r18 b3 b4 b5
theorem t127 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1114148 h b2 b5 b16 b20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1122832 h b4 b9 b13 b16 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x396562 h r1 r4 r8 r10 r11 r17 r18)
  exact f1x13056 h b8 b9 b12 b13
theorem t126 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x347145 h r0 r3 r10 r11 r14 r16 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x463875 h r0 r1 r10 r12 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x855043 h r0 r1 r10 r11 r16 r18 r19)
  exact f1x1585152 h b12 b13 b19 b20
theorem t125 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b20:B 5 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t126 h r0 r1 r3 r10 r11 r16 r17 r18 b5 b9 b13 b20
  · exact t127 h r0 r1 r3 r10 r11 r17 r18 b5 b9 b13 b16 b20
theorem t124 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1346563 h r0 r1 r10 r11 r15 r18 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x463875 h r0 r1 r10 r12 r16 r17 r18)
  exact f1x73920 h b6 b7 b13 b16
theorem t123 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x404489 h r0 r3 r10 r11 r13 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x396810 h r1 r3 r9 r10 r11 r17 r18)
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t124 h r0 r1 r3 r10 r11 r17 r18 r20 b5 b9 b13
  · exact t125 h r0 r1 r3 r10 r11 r17 r18 b5 b9 b13 b20
theorem t122 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t123 h r0 r1 r3 r10 r11 r17 r18 b5
  · exact t128 h r0 r1 r10 r11 r17 r18 b3 b5
theorem t121 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t122 h r0 r1 r10 r11 r17 r18 b5
  · exact t137 h r0 r1 r10 r11 r18 b5 b17
theorem t120 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t121 h r0 r1 r10 r11 r18 b5
  · exact t146 h r0 r10 r11 r18 b1 b5
theorem t119 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t120 h r0 r10 r11 r18 b5
  · exact t175 h r0 r11 r18 b5 b10
end A5.App.FQuadSeven
