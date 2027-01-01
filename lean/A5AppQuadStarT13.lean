import A5AppQuadStarT12
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1034 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r14:R 2 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t1035 h r0 r2 r3 r6 r14 r17 b1 b4 b5 b13
  · exact t1038 h r0 r2 r3 r6 r14 b1 b4 b5 b13 b17
theorem t1033 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1034 h r0 r2 r3 r6 r14 b1 b4 b5 b13
  · exact t1039 h r0 r2 r3 r14 b1 b4 b5 b6 b13
theorem t1032 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264780 h r2 r3 r6 r9 r11 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x11020 h r2 r3 r8 r9 r11 r13)
  exact f1x165120 h b8 b10 b15 b17
theorem t1031 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264780 h r2 r3 r6 r9 r11 r18)
  exact f1x19584 h b7 b10 b11 b14
theorem t1030 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x12940 h r2 r3 r7 r9 r12 r13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x70220 h r2 r3 r6 r9 r12 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x659525 h r0 r2 r6 r12 r17 r19)
  exact f1x558208 h b7 b10 b15 b19
theorem t1029 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x156165 h r0 r2 r9 r13 r14 r17)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t1030 h r0 r2 r3 r6 r9 r12 r13 r17 b1 b4 b5 b10 b14
  · exact t1031 h r0 r2 r3 r6 r9 r13 r17 b1 b4 b5 b10 b12 b14
theorem t1028 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r13:R 2 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t1029 h r0 r2 r3 r6 r9 r13 r17 b1 b4 b5 b10
  · exact t1032 h r0 r2 r3 r6 r9 r13 b1 b4 b5 b10 b17
theorem t1027 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x138249 h r0 r3 r10 r11 r12 r17)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x272645 h r0 r2 r8 r11 r13 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x287753 h r0 r3 r10 r13 r14 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x394764 h r2 r3 r9 r10 r17 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303173 h r0 r2 r6 r13 r15 r18)
  exact f1x99072 h b8 b9 b15 b16
theorem t1026 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x459785 h r0 r3 r10 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x852997 h r0 r2 r10 r16 r18 r19)
  exact f1x528418 h b1 b5 b12 b19
theorem t1025 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b14:B 2 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x72201 h r0 r3 r9 r11 r12 r16)
  exact f1x35136 h b6 b8 b11 b15
theorem t1024 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331845 h r0 r2 r6 r12 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x70220 h r2 r3 r6 r9 r12 r16)
  exact f1x295552 h b7 b9 b15 b18
theorem t1023 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x78085 h r0 r2 r8 r12 r13 r16)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1024 h r0 r2 r3 r6 r10 r12 r13 r16 b1 b4 b5 b7 b8 b14
  · exact t1025 h r0 r2 r3 r10 r12 r13 r16 b1 b4 b5 b6 b7 b8 b14
end A5.App.FQuadStar
