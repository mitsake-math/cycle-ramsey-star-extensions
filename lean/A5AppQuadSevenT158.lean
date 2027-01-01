import A5AppQuadSevenT157
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t142 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1346563 h r0 r1 r10 r11 r15 r18 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1317893 h r0 r2 r10 r11 r12 r18 r20)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  exact f1x37056 h b6 b7 b12 b15
theorem t141 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) (b17:B 3 6) (b19:B 4 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t142 h r0 r1 r10 r11 r18 r20 b5 b17 b19
  · exact t143 h r0 r1 r10 r11 r18 b5 b17 b19 b20
theorem t140 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x229508 h b2 b7 b15 b16 b17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x797701 h r0 r2 r10 r11 r13 r18 r19)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x789588 h r2 r4 r6 r10 r11 r18 r19)
  exact f1x73920 h b6 b7 b13 b16
theorem t139 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b7:B 1 3) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x314385 h r0 r4 r10 r11 r14 r15 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x568337 h r0 r4 r10 r11 r13 r15 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t138 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x855043 h r0 r1 r10 r11 r16 r18 r19)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x196656 h b4 b5 b16 b17)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x789650 h r1 r4 r7 r10 r11 r18 r19)
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t139 h r0 r1 r4 r10 r11 r15 r18 r19 b5 b7 b16 b17
  · exact t140 h r0 r1 r4 r10 r11 r18 r19 b5 b7 b15 b16 b17
theorem t137 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t138 h r0 r1 r10 r11 r18 r19 b5 b17
  · exact t141 h r0 r1 r10 r11 r18 b5 b17 b19
theorem t136 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b15:B 3 4) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x463875 h r0 r1 r10 r12 r16 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x855043 h r0 r1 r10 r11 r16 r18 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t135 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1346563 h r0 r1 r10 r11 r15 r18 r20)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x463875 h r0 r1 r10 r12 r16 r17 r18)
  exact f1x1114148 h b2 b5 b16 b20
theorem t134 (r0:R 0 1) (r1:R 0 2) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t135 h r0 r1 r10 r11 r15 r17 r18 b2 b3 b4 b5
  · exact t136 h r0 r1 r10 r11 r17 r18 b2 b3 b4 b5 b15
theorem t133 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1572888 h b3 b4 b19 b20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1317893 h r0 r2 r10 r11 r12 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1346563 h r0 r1 r10 r11 r15 r18 r20)
  exact f1x561416 h b3 b8 b12 b15 b19
theorem t132 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x797701 h r0 r2 r10 r11 r13 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x855043 h r0 r1 r10 r11 r16 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t131 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t132 h r0 r1 r2 r10 r11 r17 r18 r19 b3 b4 b5
  · exact t133 h r0 r1 r2 r10 r11 r17 r18 b3 b4 b5 b19
end A5.App.FQuadSeven
