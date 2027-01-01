import A5AppQuadSevenT102
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t802 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t803 h r0 r6 r13 r14 r15 b1 b11 b12
  · exact t814 h r0 r13 r14 r15 b1 b6 b11 b12
theorem t801 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x68160 h b6 b9 b11 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x442883 h r0 r1 r9 r14 r15 r17 r18)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x134208 h b6 b10 b11 b17)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  exact f1x198788 h b2 b7 b11 b16 b17
theorem t800 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x614661 h r0 r2 r8 r13 r14 r16 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t799 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b20:B 5 6) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x631811 h r0 r1 r10 r13 r15 r16 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x115986 h r1 r4 r8 r10 r14 r15 r16)
  exact f1x1572888 h b3 b4 b19 b20
theorem t798 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t799 h r0 r1 r8 r10 r13 r14 r15 r16 b5 b6 b7 b11 b12 b20
  · exact t800 h r0 r1 r8 r13 r14 r15 r16 b5 b6 b7 b10 b11 b12 b20
theorem t797 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x6528 h b7 b8 b11 b12)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t798 h r0 r1 r8 r13 r14 r15 r16 b6 b7 b11 b12
  · exact t801 h r0 r1 r8 r13 r14 r15 b6 b7 b11 b12 b16
theorem t796 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x333824 h b11 b12 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639491 h r0 r1 r9 r14 r15 r16 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x529472 h b6 b10 b12 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x661504 h b11 b12 b17 b19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x790792 h b3 b8 b12 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163523 h r0 r1 r8 r14 r15 r16 r20)
  exact f1x1310760 h b3 b5 b18 b20
theorem t795 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x134208 h b6 b10 b11 b17)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  exact f1x1179668 h b2 b4 b17 b20
theorem t794 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b20:B 5 6) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x442883 h r0 r1 r9 r14 r15 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  exact f1x529472 h b6 b10 b12 b19
theorem t793 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t794 h r0 r1 r7 r13 r14 r15 r17 r18 b5 b6 b11 b12 b20
  · exact t795 h r0 r1 r7 r13 r14 r15 r18 b5 b6 b11 b12 b17 b20
theorem t792 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t793 h r0 r1 r7 r13 r14 r15 r18 b6 b11 b12
  · exact t796 h r0 r1 r7 r13 r14 r15 b6 b11 b12 b18
theorem t791 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t792 h r0 r1 r7 r13 r14 r15 b6 b11 b12
  · exact t797 h r0 r1 r13 r14 r15 b6 b7 b11 b12
end A5.App.FQuadSeven
