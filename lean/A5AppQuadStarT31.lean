import A5AppQuadStarT30
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t818 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r17:R 3 6) (b4:B 0 5) (b9:B 1 5) (b12:B 2 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x655562 h r1 r3 r6 r7 r17 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x787968 h b9 b10 b18 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x164938 h r1 r3 r6 r10 r15 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x134410 h r1 r3 r8 r10 r11 r17)
  exact f1x333824 h b11 b12 b16 b18
theorem t817 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b9:B 1 5) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x271464 h r3 r5 r6 r10 r13 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x403496 h r3 r5 r11 r13 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x925888 h r6 r7 r13 r17 r18 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x66053 h b0 b2 b9 b16)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147850 h r1 r3 r7 r8 r14 r17)
  exact f1x575488 h b11 b14 b15 b19
theorem t816 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r17:R 3 6) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x135400 h r3 r5 r6 r7 r12 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t817 h r3 r5 r6 r7 r13 r17 r18 b4 b9 b12 b16
  · exact t818 h r3 r5 r6 r7 r13 r17 b4 b9 b12 b16 b18
theorem t815 (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t816 h r3 r5 r6 r7 r13 r17 b4 b9 b16
  · exact t819 h r3 r5 r6 r7 r13 b4 b9 b16 b17
theorem t814 (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t815 h r3 r5 r6 r7 r13 b4 b9 b16
  · exact t822 h r3 r5 r7 r13 b4 b6 b9 b16
theorem t813 (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t814 h r3 r5 r7 r13 b4 b9 b16
  · exact t829 h r5 r7 r13 b3 b4 b9 b16
theorem t812 (r5:R 0 6) (r13:R 2 5) (b4:B 0 5) (b9:B 1 5) (b16:B 3 5) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t813 h r5 r7 r13 b4 b9 b16
  · exact t838 h r5 r13 b4 b7 b9 b16
theorem t811 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266816 h b6 b9 b12 b18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x77961 h r0 r3 r7 r12 r13 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x208936 h r3 r5 r12 r13 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x660 h b2 b4 b7 b9)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x602148 h r2 r5 r12 r13 r16 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t810 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x204897 h r0 r5 r6 r13 r16 r17)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x74852 h r2 r5 r6 r10 r13 r16)
  exact f1x165120 h b8 b10 b15 b17
theorem t809 (r5:R 0 6) (r13:R 2 5) (r16:R 3 5) (b4:B 0 5) (b8:B 1 4) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x262417 h b0 b4 b8 b18)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t810 h r0 r3 r5 r6 r13 r16 b4 b8 b9 b18
  · exact t811 h r0 r3 r5 r13 r16 b4 b6 b8 b9 b18
theorem t808 (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x135400 h r3 r5 r6 r7 r12 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x49384 h r3 r5 r6 r7 r14 r15)
  exact f1x147462 h b1 b2 b14 b17
theorem t807 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b9:B 1 5) (b18:B 4 5) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x106569 h r0 r3 r6 r13 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x168033 h r0 r5 r6 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x53409 h r0 r5 r7 r12 r14 r15)
  exact f1x147462 h b1 b2 b14 b17
end A5.App.FQuadStar
