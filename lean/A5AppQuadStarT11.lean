import A5AppQuadStarT10
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1058 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t1059 h r0 r3 r9 r11 r19 b1 b2 b4 b5
  · exact t1062 h r0 r3 r9 r11 b1 b2 b4 b5 b19
theorem t1057 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1058 h r0 r3 r9 r11 b1 b2 b4 b5
  · exact t1063 h r0 r3 r11 b1 b2 b4 b5 b9
theorem t1056 (r0:R 0 1) (r3:R 0 4) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t1057 h r0 r3 r11 b1 b2 b4 b5
  · exact t1066 h r0 r3 b1 b2 b4 b5 b11
theorem t1055 (r0:R 0 1) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t1056 h r0 r3 b1 b2 b4 b5
  · exact t1069 h r0 b1 b2 b3 b4 b5
theorem t1054 (r0:R 0 1) (r2:R 0 3) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272645 h r0 r2 r8 r11 r13 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x594 h b1 b4 b6 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x156165 h r0 r2 r9 r13 r14 r17)
  exact f1x133154 h b1 b5 b11 b17
theorem t1053 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x34826 h b1 b3 b11 b15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x272645 h r0 r2 r8 r11 r13 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x156165 h r0 r2 r9 r13 r14 r17)
  exact f1x163880 h b3 b5 b15 b17
theorem t1052 (r0:R 0 1) (r2:R 0 3) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b12:B 2 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266258 h b1 b4 b12 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x528418 h b1 b5 b12 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x20520 h b3 b5 b12 b14)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t1053 h r0 r2 r6 r13 r14 r18 r19 b1 b3 b4 b5 b12
  · exact t1054 h r0 r2 r13 r14 r18 r19 b1 b3 b4 b5 b6 b12
theorem t1051 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x67602 h b1 b4 b11 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x531461 h r0 r2 r10 r11 r12 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x540682 h b1 b3 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x151813 h r0 r2 r8 r12 r14 r17)
  exact f1x196656 h b4 b5 b16 b17
theorem t1050 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x331845 h r0 r2 r6 r12 r16 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x78085 h r0 r2 r8 r12 r13 r16)
  exact f1x270346 h b1 b3 b13 b18
theorem t1049 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x594 h b1 b4 b6 b9)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1050 h r0 r2 r6 r8 r10 r12 r16 b1 b3 b4 b5 b9
  · exact t1051 h r0 r2 r6 r8 r10 r12 b1 b3 b4 b5 b9 b16
theorem t1048 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b17:B 3 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x133154 h b1 b5 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268805 h r0 r2 r9 r11 r12 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270346 h b1 b3 b13 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45573 h r0 r2 r9 r12 r13 r15)
  exact f1x163880 h b3 b5 b15 b17
theorem t1047 (r0:R 0 1) (r2:R 0 3) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270346 h b1 b3 b13 b18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x268805 h r0 r2 r9 r11 r12 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x918021 h r0 r2 r9 r17 r18 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x34826 h b1 b3 b11 b15)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x67602 h b1 b4 b11 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x331845 h r0 r2 r6 r12 r16 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x330 h b1 b3 b6 b8)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x151813 h r0 r2 r8 r12 r14 r17)
  exact f1x540682 h b1 b3 b14 b19
end A5.App.FQuadStar
