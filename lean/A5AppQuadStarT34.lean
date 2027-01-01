import A5AppQuadStarT33
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t782 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x328006 h r1 r2 r6 r8 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x630818 h r1 r5 r13 r15 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x925702 h r1 r2 r13 r17 r18 r19)
  exact f1x165120 h b8 b10 b15 b17
theorem t781 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x796708 h r2 r5 r11 r13 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x602148 h r2 r5 r12 r13 r16 r19)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t782 h r1 r2 r5 r6 r13 r16 r18 r19 b0 b4 b9 b10 b11 b12
  · exact t783 h r2 r5 r6 r13 r16 r18 r19 b0 b1 b4 b9 b10 b11 b12
theorem t780 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t781 h r2 r5 r6 r13 r16 r18 r19 b0 b4 b9 b10
  · exact t784 h r2 r5 r6 r13 r16 r18 b0 b4 b9 b10 b19
theorem t779 (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t780 h r2 r5 r6 r13 r16 r18 b0 b4 b9 b10
  · exact t785 h r5 r6 r13 r16 r18 b0 b2 b4 b9 b10
theorem t778 (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147462 h b1 b2 b14 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x463936 h r6 r10 r12 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x729408 h r6 r8 r13 r16 r17 r19)
  exact f1x540682 h b1 b3 b14 b19
theorem t777 (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x475456 h r6 r8 r14 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x868544 h r6 r7 r14 r16 r18 r19)
  exact f1x655372 h b2 b3 b17 b19
theorem t776 (r5:R 0 6) (r6:R 1 2) (r10:R 1 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x74852 h r2 r5 r6 r10 r13 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x271464 h r3 r5 r6 r10 r13 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x74914 h r1 r5 r7 r10 r13 r16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t777 h r5 r6 r7 r8 r10 r13 r14 r16 r18 b0 b1 b2 b3 b4 b9
  · exact t778 h r5 r6 r7 r8 r10 r13 r16 r18 b0 b1 b2 b3 b4 b9 b14
theorem t775 (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t776 h r5 r6 r10 r13 r16 r18 b0 b4 b9
  · exact t779 h r5 r6 r13 r16 r18 b0 b4 b9 b10
theorem t774 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331907 h r0 r1 r7 r12 r16 r18)
  exact f1x184320 h b12 b14 b15 b17
theorem t773 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b9:B 1 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331845 h r0 r2 r6 r12 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x74852 h r2 r5 r6 r10 r13 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x558208 h b7 b10 b15 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x90273 h r0 r5 r7 r13 r14 r16)
  exact f1x184320 h b12 b14 b15 b17
theorem t772 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x204897 h r0 r5 r6 r13 r16 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x794721 h r0 r5 r6 r13 r18 r19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t773 h r0 r2 r5 r6 r13 r16 r18 b4 b9 b17 b19
  · exact t774 h r0 r5 r6 r13 r16 r18 b2 b4 b9 b17 b19
theorem t771 (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b9:B 1 5) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t772 h r0 r5 r6 r13 r16 r18 b4 b9
  · exact t775 h r5 r6 r13 r16 r18 b0 b4 b9
end A5.App.FQuadStar
