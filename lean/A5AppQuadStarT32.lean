import A5AppQuadStarT31
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t806 (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t807 h r0 r5 r6 r7 r8 r12 r13 r15 r16 b1 b2 b4 b9 b18
  · exact t808 h r5 r6 r7 r8 r12 r13 r15 r16 b0 b1 b2 b4 b9 b18
theorem t805 (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x78085 h r0 r2 r8 r12 r13 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x74060 h r2 r3 r6 r8 r13 r16)
  exact f1x262665 h b0 b3 b9 b18
theorem t804 (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (b1:B 0 2) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t805 h r2 r5 r6 r8 r12 r13 r16 b1 b4 b9 b18
  · exact t806 h r5 r6 r8 r12 r13 r16 b1 b2 b4 b9 b18
theorem t803 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b7:B 1 3) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x295552 h b7 b9 b15 b18)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x106755 h r0 r1 r8 r13 r15 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x630818 h r1 r5 r13 r15 r16 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x74060 h r2 r3 r6 r8 r13 r16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x122920 h r3 r5 r13 r14 r15 r16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x208936 h r3 r5 r12 r13 r16 r17)
  exact f1x266816 h b6 b9 b12 b18
theorem t802 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x74122 h r1 r3 r7 r8 r13 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x74914 h r1 r5 r7 r10 r13 r16)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262665 h b0 b3 b9 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x106755 h r0 r1 r8 r13 r15 r16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x90273 h r0 r5 r7 r13 r14 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x78085 h r0 r2 r8 r12 r13 r16)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x266816 h b6 b9 b12 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x204897 h r0 r5 r6 r13 r16 r17)
  exact f1x184320 h b12 b14 b15 b17
theorem t801 (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t802 h r1 r5 r7 r8 r13 r16 b4 b9 b18
  · exact t803 h r1 r5 r8 r13 r16 b4 b7 b9 b18
theorem t800 (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t801 h r1 r5 r8 r13 r16 b4 b9 b18
  · exact t804 h r5 r8 r13 r16 b1 b4 b9 b18
theorem t799 (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t800 h r5 r8 r13 r16 b4 b9 b18
  · exact t809 h r5 r13 r16 b4 b8 b9 b18
theorem t798 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x462882 h r1 r5 r12 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x729098 h r1 r3 r13 r16 r17 r19)
  exact f1x540992 h b6 b8 b14 b19
theorem t797 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x475146 h r1 r3 r14 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x868358 h r1 r2 r14 r16 r18 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t796 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t797 h r1 r2 r3 r5 r13 r14 r16 r18 b4 b6 b7 b8 b9
  · exact t798 h r1 r2 r3 r5 r13 r16 r18 b4 b6 b7 b8 b9 b14
theorem t795 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r13:R 2 5) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x459041 h r0 r5 r8 r16 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x462882 h r1 r5 r12 r16 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x434210 h r1 r5 r13 r15 r17 r18)
  exact f1x37056 h b6 b7 b12 b15
end A5.App.FQuadStar
