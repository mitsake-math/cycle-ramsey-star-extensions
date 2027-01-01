import A5AppQuadSevenT162
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t82 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t83 h r0 r5 r8 r9 r10 r11 r18 b6 b7
  · exact t86 h r0 r5 r8 r9 r11 r18 b6 b7 b10
theorem t81 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t82 h r0 r5 r8 r9 r11 r18 b6 b7
  · exact t89 h r0 r5 r8 r11 r18 b6 b7 b9
theorem t80 (r0:R 0 1) (r5:R 0 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t81 h r0 r5 r8 r11 r18 b6 b7
  · exact t98 h r0 r5 r11 r18 b6 b7 b8
theorem t79 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x529472 h b6 b10 b12 b19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  exact f1x1585152 h b12 b13 b19 b20
theorem t78 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x13056 h b8 b9 b12 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313186 h r1 r5 r7 r8 r11 r18 r20)
  exact f1x1065536 h b6 b9 b14 b20
theorem t77 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x28738 h b1 b6 b12 b13 b14)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t78 h r0 r1 r5 r7 r11 r18 r19 b6 b12 b13 b14
  · exact t79 h r0 r1 r5 r7 r11 r18 b6 b12 b13 b14 b19
theorem t76 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x529472 h b6 b10 b12 b19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x540682 h b1 b3 b14 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  exact f1x184320 h b12 b14 b15 b17
theorem t75 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t76 h r0 r5 r7 r11 r13 r18 b6 b12 b14
  · exact t77 h r0 r5 r7 r11 r18 b6 b12 b13 b14
theorem t74 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b6:B 1 2) (b14:B 2 6) (b17:B 3 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1721344 h b10 b14 b17 b19 b20)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x269488 h r4 r5 r7 r10 r11 r12 r18)
  exact f1x1179668 h b2 b4 b17 b20
theorem t73 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (r19:R 4 6) (b6:B 1 2) (b14:B 2 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  exact f1x221184 h b13 b14 b16 b17
theorem t72 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b6:B 1 2) (b14:B 2 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1065536 h b6 b9 b14 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t73 h r0 r5 r7 r9 r11 r12 r18 r19 b6 b14 b17 b20
  · exact t74 h r0 r5 r7 r9 r11 r12 r18 b6 b14 b17 b19 b20
theorem t71 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b14:B 2 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t72 h r0 r5 r7 r11 r12 r18 b6 b14
  · exact t75 h r0 r5 r7 r11 r18 b6 b12 b14
end A5.App.FQuadSeven
