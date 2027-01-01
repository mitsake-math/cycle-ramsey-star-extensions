import A5AppQuadSevenT98
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t850 (r0:R 0 1) (r3:R 0 4) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t851 h r0 r3 r6 r13 r17 b11 b12 b15
  · exact t858 h r0 r3 r13 r17 b6 b11 b12 b15
theorem t849 (r0:R 0 1) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t850 h r0 r3 r13 r17 b11 b12 b15
  · exact t861 h r0 r13 r17 b3 b11 b12 b15
theorem t848 (r0:R 0 1) (r13:R 2 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t849 h r0 r13 r17 b11 b12 b15
  · exact t866 h r0 r13 b11 b12 b15 b17
theorem t847 (r0:R 0 1) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (b1:B 0 2) (b5:B 0 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  exact f1x1331200 h b12 b14 b18 b20
theorem t846 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x147462 h b1 b2 b14 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  exact f1x1132544 h b11 b14 b16 b20
theorem t845 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x266258 h b1 b4 b12 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x172400 h r4 r5 r6 r8 r13 r15 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565488 h r4 r5 r6 r7 r13 r15 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x540682 h b1 b3 b14 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  exact f1x1331200 h b12 b14 b18 b20
theorem t844 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t845 h r0 r5 r6 r13 r15 r17 b1 b11 b12 b14
  · exact t846 h r0 r5 r6 r13 r15 b1 b11 b12 b14 b17
theorem t843 (r0:R 0 1) (r13:R 2 5) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x22594 h b1 b6 b11 b12 b14)
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t844 h r0 r5 r6 r13 r15 b1 b11 b12 b14
  · exact t847 h r0 r6 r13 r15 b1 b5 b11 b12 b14
theorem t842 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r15:R 3 4) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  exact f1x1331200 h b12 b14 b18 b20
theorem t841 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x147648 h b6 b7 b14 b17)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x631811 h r0 r1 r10 r13 r15 r16 r19)
  exact f1x1132544 h b11 b14 b16 b20
theorem t840 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x566790 h r1 r2 r9 r10 r13 r15 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x20520 h b3 b5 b12 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x172834 h r1 r5 r8 r9 r13 r15 r17)
  exact f1x540992 h b6 b8 b14 b19
theorem t839 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t840 h r0 r1 r10 r13 r15 r17 b6 b11 b12 b14
  · exact t841 h r0 r1 r10 r13 r15 b6 b11 b12 b14 b17
end A5.App.FQuadSeven
