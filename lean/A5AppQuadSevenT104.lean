import A5AppQuadSevenT103
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t790 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x198788 h b2 b7 b11 b16 b17)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  exact f1x1114148 h b2 b5 b16 b20
theorem t789 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x582149 h r0 r2 r9 r13 r14 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  exact f1x198144 h b9 b10 b16 b17
theorem t788 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t789 h r0 r1 r2 r6 r13 r14 r15 r18 r19 b11 b12 b16 b17
  · exact t790 h r0 r1 r6 r13 r14 r15 r18 r19 b2 b11 b12 b16 b17
theorem t787 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x442883 h r0 r1 r9 r14 r15 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  exact f1x1584 h b4 b5 b9 b10
theorem t786 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t787 h r0 r1 r6 r13 r14 r15 r17 r18 b11 b12 b16
  · exact t788 h r0 r1 r6 r13 r14 r15 r18 b11 b12 b16 b17
theorem t785 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x790792 h b3 b8 b12 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  exact f1x1572888 h b3 b4 b19 b20
theorem t784 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x188689 h r0 r4 r8 r13 r14 r15 r17)
  exact f1x1572888 h b3 b4 b19 b20
theorem t783 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t784 h r0 r1 r2 r6 r8 r13 r14 r15 r16 r17 b3 b11 b12 b19
  · exact t785 h r0 r1 r2 r6 r13 r14 r15 r16 r17 b3 b8 b11 b12 b19
theorem t782 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  exact f1x787968 h b9 b10 b18 b19
theorem t781 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t782 h r0 r1 r3 r6 r13 r14 r15 r16 r17 b11 b12 b19
  · exact t783 h r0 r1 r6 r13 r14 r15 r16 r17 b3 b11 b12 b19
theorem t780 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x631811 h r0 r1 r10 r13 r15 r16 r19)
  exact f1x1584 h b4 b5 b9 b10
theorem t779 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t780 h r0 r1 r6 r13 r14 r15 r16 r19 b11 b12
  · exact t781 h r0 r1 r6 r13 r14 r15 r16 b11 b12 b19
end A5.App.FQuadSeven
