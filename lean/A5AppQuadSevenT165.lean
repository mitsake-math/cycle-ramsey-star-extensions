import A5AppQuadSevenT164
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t58 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  exact f1x1179668 h b2 b4 b17 b20
theorem t57 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x346401 h r0 r5 r8 r11 r14 r16 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x281008 h r4 r5 r7 r8 r11 r14 r18)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t58 h r0 r5 r7 r8 r11 r13 r14 r18 b4 b6 b16
  · exact t59 h r0 r5 r7 r8 r11 r14 r18 b4 b6 b13 b16
theorem t56 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t57 h r0 r5 r7 r8 r11 r14 r18 b6
  · exact t62 h r0 r5 r7 r11 r14 r18 b6 b8
theorem t55 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t56 h r0 r5 r7 r11 r14 r18 b6
  · exact t71 h r0 r5 r7 r11 r18 b6 b14
theorem t54 (r0:R 0 1) (r5:R 0 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t55 h r0 r5 r7 r11 r18 b6
  · exact t80 h r0 r5 r11 r18 b6 b7
theorem t53 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x655372 h b2 b3 b17 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1671168 h b15 b16 b19 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  exact f1x184320 h b12 b14 b15 b17
theorem t52 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1179668 h b2 b4 b17 b20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x805009 h r0 r4 r7 r11 r14 r18 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t51 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x229508 h b2 b7 b15 b16 b17)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t52 h r0 r5 r6 r7 r11 r18 r19 b2 b15 b16 b17
  · exact t53 h r0 r5 r6 r7 r11 r18 b2 b15 b16 b17 b19
theorem t50 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x558208 h b7 b10 b15 b19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x655744 h b7 b8 b17 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  exact f1x1671168 h b15 b16 b19 b20
theorem t49 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x789092 h r2 r5 r6 r9 r11 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  exact f1x1180288 h b7 b9 b17 b20
theorem t48 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b7:B 1 3) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t49 h r0 r2 r5 r6 r11 r18 r19 b7 b15 b16 b17
  · exact t50 h r0 r2 r5 r6 r11 r18 b7 b15 b16 b17 b19
theorem t47 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1671168 h b15 b16 b19 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1313124 h r2 r5 r6 r8 r11 r18 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x99072 h b8 b9 b15 b16)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x165120 h b8 b10 b15 b17)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1313868 h r2 r3 r6 r10 r11 r18 r20)
  exact f1x561416 h b3 b8 b12 b15 b19
end A5.App.FQuadSeven
