import A5AppQuadSevenT101
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t814 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t815 h r0 r2 r13 r14 r15 b1 b6 b11 b12
  · exact t822 h r0 r13 r14 r15 b1 b2 b6 b11 b12
theorem t813 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x67602 h b1 b4 b11 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  exact f1x198788 h b2 b7 b11 b16 b17
theorem t812 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b20:B 5 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x614537 h r0 r3 r7 r13 r14 r16 r19)
  exact f1x528418 h b1 b5 b12 b19
theorem t811 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x115304 h r3 r5 r6 r9 r14 r15 r16)
  exact f1x1573632 h b8 b9 b19 b20
theorem t810 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1163337 h r0 r3 r6 r14 r15 r16 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x123913 h r0 r3 r10 r13 r14 r15 r16)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t811 h r0 r3 r5 r6 r13 r14 r15 r16 b1 b2 b10 b11 b12 b20
  · exact t812 h r0 r3 r6 r13 r14 r15 r16 b1 b2 b5 b10 b11 b12 b20
theorem t809 (r0:R 0 1) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t810 h r0 r3 r6 r13 r14 r15 r16 b1 b2 b11 b12
  · exact t813 h r0 r3 r6 r13 r14 r15 b1 b2 b11 b12 b16
theorem t808 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x266258 h b1 b4 b12 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x333824 h b11 b12 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x639057 h r0 r4 r6 r14 r15 r16 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x528418 h b1 b5 b12 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x123169 h r0 r5 r8 r13 r14 r15 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x661504 h b11 b12 b17 b19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x790792 h b3 b8 b12 b18 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x188937 h r0 r3 r9 r13 r14 r15 r17)
  exact f1x1573632 h b8 b9 b19 b20
theorem t807 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b1:B 0 2) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b17:B 3 6) (b20:B 5 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x311908 h r2 r5 r6 r9 r14 r15 r18)
  exact f1x1180288 h b7 b9 b17 b20
theorem t806 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b20:B 5 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x528418 h b1 b5 b12 b19
theorem t805 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1359941 h r0 r2 r6 r14 r15 r18 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x320517 h r0 r2 r10 r13 r14 r15 r18)
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t806 h r0 r2 r6 r13 r14 r15 r17 r18 b1 b10 b11 b12 b20
  · exact t807 h r0 r2 r6 r13 r14 r15 r18 b1 b10 b11 b12 b17 b20
theorem t804 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t805 h r0 r2 r6 r13 r14 r15 r18 b1 b11 b12
  · exact t808 h r0 r2 r6 r13 r14 r15 b1 b11 b12 b18
theorem t803 (r0:R 0 1) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t804 h r0 r2 r6 r13 r14 r15 b1 b11 b12
  · exact t809 h r0 r6 r13 r14 r15 b1 b2 b11 b12
end A5.App.FQuadSeven
