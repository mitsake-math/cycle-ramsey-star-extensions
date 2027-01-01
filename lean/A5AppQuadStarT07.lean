import A5AppQuadStarT06
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1106 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x655686 h r1 r2 r6 r8 r17 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x134410 h r1 r3 r8 r10 r11 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147788 h r2 r3 r6 r8 r14 r17)
  exact f1x575488 h b11 b14 b15 b19
theorem t1105 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x164938 h r1 r3 r6 r10 r15 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x136268 h r2 r3 r6 r10 r12 r17)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t1106 h r1 r2 r3 r6 r8 r10 r17 b0 b4 b5 b9 b12 b15
  · exact t1107 h r1 r2 r3 r6 r10 r17 b0 b4 b5 b8 b9 b12 b15
theorem t1104 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t1105 h r1 r2 r3 r6 r10 r17 b0 b4 b5 b9
  · exact t1108 h r1 r2 r3 r6 r10 b0 b4 b5 b9 b17
theorem t1103 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1104 h r1 r2 r3 r6 r10 b0 b4 b5 b9
  · exact t1109 h r1 r2 r3 r10 b0 b4 b5 b6 b9
theorem t1102 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x131233 h b0 b5 b7 b17)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41610 h r1 r3 r7 r9 r13 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12940 h r2 r3 r7 r9 r12 r13)
  exact f1x184320 h b12 b14 b15 b17
theorem t1101 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x270540 h r2 r3 r6 r7 r13 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264780 h r2 r3 r6 r9 r11 r18)
  exact f1x19584 h b7 b10 b11 b14
theorem t1100 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41734 h r1 r2 r8 r9 r13 r15)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11020 h r2 r3 r8 r9 r11 r13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x74060 h r2 r3 r6 r8 r13 r16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x655686 h r1 r2 r6 r8 r17 r19)
  exact f1x575488 h b11 b14 b15 b19
theorem t1099 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x140806 h r1 r2 r9 r10 r13 r17)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t1100 h r1 r2 r3 r6 r8 r9 r13 r17 b0 b4 b5 b10 b14
  · exact t1101 h r1 r2 r3 r6 r9 r13 r17 b0 b4 b5 b8 b10 b14
theorem t1098 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t1099 h r1 r2 r3 r6 r9 r13 r17 b0 b4 b5 b14
  · exact t1102 h r1 r2 r3 r6 r9 r13 b0 b4 b5 b14 b17
theorem t1097 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x65681 h b0 b4 b7 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x147850 h r1 r3 r7 r8 r14 r17)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264842 h r1 r3 r7 r9 r11 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x266886 h r1 r2 r7 r9 r12 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x280074 h r1 r3 r9 r10 r14 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x417804 h r2 r3 r13 r14 r17 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295494 h r1 r2 r6 r9 r15 r18)
  exact f1x110592 h b12 b13 b15 b16
theorem t1096 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b10:B 1 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x262417 h b0 b4 b8 b18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x475146 h r1 r3 r14 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x868358 h r1 r2 r14 r16 r18 r19)
  exact f1x524577 h b0 b5 b8 b19
theorem t1095 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r8:R 1 4) (r9:R 1 5) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41734 h r1 r2 r8 r9 r13 r15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x74122 h r1 r3 r7 r8 r13 r16)
  exact f1x37056 h b6 b7 b12 b15
end A5.App.FQuadStar
