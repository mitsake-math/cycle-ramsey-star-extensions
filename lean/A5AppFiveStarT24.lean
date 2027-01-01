import A5AppFiveStarT23
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t222 (r0:R 0 1) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t223 h r0 r5 r13 r15 r16 r17 b11 b12 b19
  · exact t226 h r0 r13 r15 r16 r17 b5 b11 b12 b19
theorem t221 (r0:R 0 1) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t222 h r0 r13 r15 r16 r17 b11 b12 b19
  · exact t227 h r0 r15 r16 r17 b11 b12 b13 b19
theorem t220 (r0:R 0 1) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x558085 h r0 r2 r10 r15 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x98825 h r0 r3 r9 r15 r16)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1584 h b4 b5 b9 b10)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x557217 h r0 r5 r7 r15 r19)
  exact f1x10880 h b7 b9 b11 b13
theorem t219 (r0:R 0 1) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b2:B 0 3) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x98825 h r0 r3 r9 r15 r16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x106506 h r1 r3 r13 r15 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270409 h r0 r3 r6 r13 r18)
  exact f1x266258 h b1 b4 b12 b18
theorem t218 (r0:R 0 1) (r2:R 0 3) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x73797 h r0 r2 r6 r13 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x558085 h r0 r2 r10 r15 r19)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x655621 h r0 r2 r8 r17 r19)
  exact f1x21760 h b8 b10 b12 b14
theorem t217 (r0:R 0 1) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x647168 h r13 r14 r15 r16 r19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t218 h r0 r2 r13 r15 r16 r19 b4 b11 b12 b14
  · exact t219 h r0 r13 r15 r16 r19 b2 b4 b11 b12 b14
theorem t216 (r0:R 0 1) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t217 h r0 r13 r15 r16 r19 b4 b11 b12
  · exact t220 h r0 r15 r16 r19 b4 b11 b12 b13
theorem t215 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b3:B 0 4) (b5:B 0 6) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1320 h b3 b5 b8 b10)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x558085 h r0 r2 r10 r15 r19)
  exact f1x6156 h b2 b3 b11 b12
theorem t214 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b5:B 0 6) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x98825 h r0 r3 r9 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x655497 h r0 r3 r7 r17 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x32970 h r1 r3 r6 r7 r15)
  exact f1x266816 h b6 b9 b12 b18
theorem t213 (r0:R 0 1) (r4:R 0 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x98577 h r0 r4 r8 r15 r16)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x622640 h r4 r5 r15 r16 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295057 h r0 r4 r7 r15 r18)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t214 h r0 r3 r4 r7 r15 r16 r19 b5 b8 b11 b12 b18
  · exact t215 h r0 r4 r7 r15 r16 r19 b3 b5 b8 b11 b12 b18
theorem t212 (r0:R 0 1) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t213 h r0 r4 r15 r16 r19 b11 b12
  · exact t216 h r0 r15 r16 r19 b4 b11 b12
theorem t211 (r0:R 0 1) (r15:R 3 4) (r16:R 3 5) (b11:B 2 3) (b12:B 2 4) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t212 h r0 r15 r16 r19 b11 b12
  · exact t221 h r0 r15 r16 b11 b12 b19
end A5.App.FFiveStar
