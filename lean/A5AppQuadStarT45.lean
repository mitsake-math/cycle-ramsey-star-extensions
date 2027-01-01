import A5AppQuadStarT44
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t650 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t651 h r1 r5 r7 r9 r13 r18 r19 b2 b4 b16 b17
  · exact t654 h r1 r5 r7 r9 r13 r18 b2 b4 b16 b17 b19
theorem t649 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x270726 h r1 r2 r7 r8 r13 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25252 h r2 r5 r7 r9 r13 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787108 h r2 r5 r7 r9 r18 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x540992 h b6 b8 b14 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295494 h r1 r2 r6 r9 r15 r18)
  exact f1x184320 h b12 b14 b15 b17
theorem t648 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x139938 h r1 r5 r7 r9 r13 r17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t649 h r1 r2 r5 r7 r9 r13 r18 b4 b16 b17
  · exact t650 h r1 r5 r7 r9 r13 r18 b2 b4 b16 b17
theorem t647 (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b16:B 3 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t648 h r1 r5 r7 r9 r13 r18 b4 b16
  · exact t655 h r5 r7 r9 r13 r18 b1 b4 b16
theorem t646 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r18:R 4 5) (b4:B 0 5) (b16:B 3 5) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t647 h r5 r7 r9 r13 r18 b4 b16
  · exact t662 h r5 r9 r13 r18 b4 b7 b16
theorem t645 (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (b4:B 0 5) (b16:B 3 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t646 h r5 r9 r13 r18 b4 b16
  · exact t675 h r5 r9 r13 b4 b16 b18
theorem t644 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x21760 h b8 b10 b12 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x156165 h r0 r2 r9 r13 r14 r17)
  exact f1x165120 h b8 b10 b15 b17
theorem t643 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x91141 h r0 r2 r10 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x205827 h r0 r1 r10 r13 r16 r17)
  exact f1x184320 h b12 b14 b15 b17
theorem t642 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t643 h r0 r1 r2 r5 r9 r10 r13 r16 b4 b8 b12 b15 b18
  · exact t644 h r0 r1 r2 r5 r9 r13 r16 b4 b8 b10 b12 b15 b18
theorem t641 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x529472 h b6 b10 b12 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x204897 h r0 r5 r6 r13 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x82532 h r2 r5 r6 r9 r14 r16)
  exact f1x21760 h b8 b10 b12 b14
theorem t640 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x205827 h r0 r1 r10 r13 r16 r17)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x69154 h r1 r5 r9 r10 r11 r16)
  exact f1x661504 h b11 b12 b17 b19
theorem t639 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x623137 h r0 r5 r9 r15 r16 r19)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t640 h r0 r1 r5 r9 r10 r13 r15 r16 b4 b8 b12 b18 b19
  · exact t641 h r0 r1 r5 r9 r13 r15 r16 b4 b8 b10 b12 b18 b19
end A5.App.FQuadStar
