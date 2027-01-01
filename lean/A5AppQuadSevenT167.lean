import A5AppQuadSevenT166
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t34 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b16:B 3 5) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t33 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x854113 h r0 r5 r6 r11 r16 r18 r19)
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t34 h r0 r5 r6 r9 r11 r15 r18 r19 b16 b17 b20
  · exact t35 h r0 r5 r6 r11 r15 r18 r19 b9 b16 b17 b20
theorem t32 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (b17:B 3 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1345633 h r0 r5 r6 r11 r15 r18 r20)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t33 h r0 r5 r6 r11 r15 r18 r19 b17 b20
  · exact t36 h r0 r5 r6 r11 r15 r18 b17 b19 b20
theorem t31 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b17:B 3 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t32 h r0 r5 r6 r11 r15 r18 b17
  · exact t39 h r0 r5 r6 r11 r18 b15 b17
theorem t30 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b12:B 2 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x36870 h b1 b2 b12 b15)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1345633 h r0 r5 r6 r11 r15 r18 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  exact f1x12312 h b3 b4 b12 b13
theorem t29 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  exact f1x73734 h b1 b2 b13 b16
theorem t28 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t29 h r0 r5 r6 r11 r12 r17 r18 b1 b2 b3 b4
  · exact t30 h r0 r5 r6 r11 r17 r18 b1 b2 b3 b4 b12
theorem t27 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b12:B 2 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  exact f1x561416 h b3 b8 b12 b15 b19
theorem t26 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t25 (r0:R 0 1) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t26 h r0 r2 r5 r6 r11 r12 r17 r18 b1 b3 b4
  · exact t27 h r0 r2 r5 r6 r11 r17 r18 b1 b3 b4 b12
theorem t24 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t25 h r0 r2 r5 r6 r11 r17 r18 b1 b3 b4
  · exact t28 h r0 r5 r6 r11 r17 r18 b1 b2 b3 b4
theorem t23 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b15:B 3 4) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x98328 h b3 b4 b15 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x854113 h r0 r5 r6 r11 r16 r18 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  exact f1x561416 h b3 b8 b12 b15 b19
end A5.App.FQuadSeven
