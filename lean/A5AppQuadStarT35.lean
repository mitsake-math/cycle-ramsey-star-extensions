import A5AppQuadStarT34
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t770 (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t771 h r5 r6 r13 r16 r18 b4 b9
  · exact t786 h r5 r13 r16 r18 b4 b6 b9
theorem t769 (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t770 h r5 r13 r16 r18 b4 b9
  · exact t799 h r5 r13 r16 b4 b9 b18
theorem t768 (r5:R 0 6) (r13:R 2 5) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t769 h r5 r13 r16 b4 b9
  · exact t812 h r5 r13 b4 b9 b16
theorem t767 (r5:R 0 6) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t768 h r5 r13 b4 b9
  · exact t847 h r5 b4 b9 b13
theorem t766 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x296484 h r2 r5 r9 r10 r15 r18)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8273 h b0 b4 b6 b13)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x426529 h r0 r5 r9 r15 r17 r18)
  exact f1x134208 h b6 b10 b11 b17
theorem t765 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x283169 h r0 r5 r9 r12 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x787042 h r1 r5 r6 r9 r18 r19)
  exact f1x575488 h b11 b14 b15 b19
theorem t764 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x168033 h r0 r5 r6 r12 r15 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x37988 h r2 r5 r6 r10 r12 r15)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x19584 h b7 b10 b11 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573509 h r0 r2 r6 r14 r15 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t763 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x65681 h b0 b4 b7 b16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x73920 h b6 b7 b13 b16)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t764 h r0 r1 r2 r5 r6 r9 r12 r15 b4 b7 b11 b13 b16
  · exact t765 h r0 r1 r2 r5 r6 r9 r12 b4 b7 b11 b13 b15 b16
theorem t762 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x8273 h b0 b4 b6 b13)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x659587 h r0 r1 r7 r12 r17 r19)
  exact f1x811008 h b13 b14 b18 b19
theorem t761 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b4:B 0 5) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x557282 h r1 r5 r6 r7 r15 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x811008 h b13 b14 b18 b19)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x53409 h r0 r5 r7 r12 r14 r15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x20900 h r2 r5 r7 r8 r12 r14)
  exact f1x262417 h b0 b4 b8 b18
theorem t760 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x305152 h b11 b13 b15 b18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x38050 h r1 r5 r7 r10 r12 r15)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t761 h r1 r2 r5 r6 r7 r9 r12 r15 b4 b10 b11 b13 b16 b18
  · exact t762 h r1 r2 r5 r7 r9 r12 r15 b4 b6 b10 b11 b13 b16 b18
theorem t759 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t760 h r1 r2 r5 r7 r9 r12 b4 b11 b13 b16
  · exact t763 h r1 r2 r5 r9 r12 b4 b7 b11 b13 b16
end A5.App.FQuadStar
