import A5AppQuadStarT11
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1046 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45573 h r0 r2 r9 r12 r13 r15)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x156165 h r0 r2 r9 r13 r14 r17)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x34826 h b1 b3 b11 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268805 h r0 r2 r9 r11 r12 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540682 h b1 b3 b14 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x659525 h r0 r2 r6 r12 r17 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x531461 h r0 r2 r10 r11 r12 r19)
  exact f1x1122 h b1 b5 b6 b10
theorem t1045 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t1046 h r0 r2 r9 r12 r13 r17 b1 b3 b4 b5
  · exact t1047 h r0 r2 r9 r12 r17 b1 b3 b4 b5 b13
theorem t1044 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t1045 h r0 r2 r9 r12 r17 b1 b3 b4 b5
  · exact t1048 h r0 r2 r9 r12 b1 b3 b4 b5 b17
theorem t1043 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1044 h r0 r2 r9 r12 b1 b3 b4 b5
  · exact t1049 h r0 r2 r12 b1 b3 b4 b5 b9
theorem t1042 (r0:R 0 1) (r2:R 0 3) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t1043 h r0 r2 r12 b1 b3 b4 b5
  · exact t1052 h r0 r2 b1 b3 b4 b5 b12
theorem t1041 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x591372 h r2 r3 r9 r10 r16 r19)
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x133154 h b1 b5 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x459785 h r0 r3 r10 r16 r17 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t1040 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b13:B 2 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x52233 h r0 r3 r10 r11 r14 r15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x19724 h r2 r3 r8 r10 r11 r14)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270656 h b6 b8 b13 b18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x268805 h r0 r2 r9 r11 r12 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x394764 h r2 r3 r9 r10 r17 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x542857 h r0 r3 r7 r11 r14 r19)
  exact f1x37056 h b6 b7 b12 b15
theorem t1039 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r14:R 2 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b13:B 2 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1122 h b1 b5 b6 b10)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t1040 h r0 r2 r3 r9 r10 r11 r14 b1 b4 b5 b6 b13
  · exact t1041 h r0 r2 r3 r9 r10 r14 b1 b4 b5 b6 b11 b13
theorem t1038 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r14:R 2 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x196656 h b4 b5 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x266258 h b1 b4 b12 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x72201 h r0 r3 r9 r11 r12 r16)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x52233 h r0 r3 r10 r11 r14 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x531461 h r0 r2 r10 r11 r12 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t1037 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x540876 h r2 r3 r6 r7 r14 r19)
  exact f1x6528 h b7 b8 b11 b12
theorem t1036 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r12:R 2 4) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x659525 h r0 r2 r6 r12 r17 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x151689 h r0 r3 r7 r12 r14 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x136268 h r2 r3 r6 r10 r12 r17)
  exact f1x558208 h b7 b10 b15 b19
theorem t1035 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r14:R 2 6) (r17:R 3 6) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x180297 h r0 r3 r6 r14 r15 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x147788 h r2 r3 r6 r8 r14 r17)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t1036 h r0 r2 r3 r6 r12 r14 r17 b1 b4 b5 b8 b13 b15
  · exact t1037 h r0 r2 r3 r6 r14 r17 b1 b4 b5 b8 b12 b13 b15
end A5.App.FQuadStar
