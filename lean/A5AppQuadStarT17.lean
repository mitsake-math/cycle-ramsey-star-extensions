import A5AppQuadStarT16
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t986 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x41610 h r1 r3 r7 r9 r13 r15)
  exact f1x266816 h b6 b9 b12 b18
theorem t985 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x106755 h r0 r1 r8 r13 r15 r16)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t986 h r0 r1 r3 r7 r10 r13 r15 r16 b2 b4 b5 b6 b8 b17
  · exact t987 h r0 r1 r3 r10 r13 r15 r16 b2 b4 b5 b6 b7 b8 b17
theorem t984 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x205827 h r0 r1 r10 r13 r16 r17)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t985 h r0 r1 r3 r10 r13 r15 r16 b2 b4 b5 b17
  · exact t988 h r0 r1 r3 r10 r13 r16 b2 b4 b5 b15 b17
theorem t983 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r10:R 1 6) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t984 h r0 r1 r3 r10 r13 r16 b2 b4 b5
  · exact t989 h r0 r1 r3 r10 r16 b2 b4 b5 b13
theorem t982 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r16:R 3 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t983 h r0 r1 r3 r10 r16 b2 b4 b5
  · exact t990 h r0 r1 r3 r16 b2 b4 b5 b10
theorem t981 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t982 h r0 r1 r3 r16 b2 b4 b5
  · exact t995 h r0 r1 r3 b2 b4 b5 b16
theorem t980 (r0:R 0 1) (r1:R 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t981 h r0 r1 r3 b2 b4 b5
  · exact t1004 h r0 r1 b2 b3 b4 b5
theorem t979 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x140806 h r1 r2 r9 r10 r13 r17)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x20520 h b3 b5 b12 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x91141 h r0 r2 r10 r13 r14 r16)
  exact f1x196656 h b4 b5 b16 b17
theorem t978 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b18:B 4 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x531461 h r0 r2 r10 r11 r12 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x529542 h r1 r2 r7 r10 r12 r19)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x328064 h b7 b8 b16 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x102915 h r0 r1 r9 r12 r15 r16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x83462 h r1 r2 r9 r10 r14 r16)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x205827 h r0 r1 r10 r13 r16 r17)
  exact f1x163880 h b3 b5 b15 b17
theorem t977 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t978 h r0 r1 r2 r9 r10 r12 r19 b3 b4 b5 b8 b18
  · exact t979 h r0 r1 r2 r9 r10 r19 b3 b4 b5 b8 b12 b18
theorem t976 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x78085 h r0 r2 r8 r12 r13 r16)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x168963 h r0 r1 r10 r12 r15 r17)
  exact f1x196656 h b4 b5 b16 b17
theorem t975 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r14:R 2 6) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x163880 h b3 b5 b15 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x151813 h r0 r2 r8 r12 r14 r17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x655686 h r1 r2 r6 r8 r17 r19)
  exact f1x37056 h b6 b7 b12 b15
end A5.App.FQuadStar
