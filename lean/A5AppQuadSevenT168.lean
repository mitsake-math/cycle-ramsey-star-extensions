import A5AppQuadSevenT167
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t22 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1345633 h r0 r5 r6 r11 r15 r18 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x660 h b2 b4 b7 b9)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t21 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t22 h r0 r1 r5 r6 r11 r15 r17 r18 b2 b3 b4
  · exact t23 h r0 r1 r5 r6 r11 r17 r18 b2 b3 b4 b15
theorem t20 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x792 h b3 b4 b8 b9)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x426594 h r1 r5 r6 r9 r15 r17 r18)
  exact f1x561416 h b3 b8 b12 b15 b19
theorem t19 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x459106 h r1 r5 r6 r8 r16 r17 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t18 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t19 h r0 r1 r2 r5 r6 r8 r11 r17 r18 b3 b4
  · exact t20 h r0 r1 r2 r5 r6 r11 r17 r18 b3 b4 b8
theorem t17 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t18 h r0 r1 r2 r5 r6 r11 r17 r18 b3 b4
  · exact t21 h r0 r1 r5 r6 r11 r17 r18 b2 b3 b4
theorem t16 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t17 h r0 r1 r5 r6 r11 r17 r18 b3 b4
  · exact t24 h r0 r5 r6 r11 r17 r18 b1 b3 b4
theorem t15 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b8:B 1 4) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x561416 h b3 b8 b12 b15 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1345633 h r0 r5 r6 r11 r15 r18 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  exact f1x1585152 h b12 b13 b19 b20
theorem t14 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b8:B 1 4) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x462945 h r0 r5 r6 r12 r16 r17 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x397552 h r4 r5 r6 r7 r12 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x396 h b2 b3 b7 b8)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  exact f1x1115264 h b7 b10 b16 b20
theorem t13 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x395632 h r4 r5 r6 r8 r11 r17 r18)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t14 h r0 r4 r5 r6 r11 r12 r17 r18 b3 b8 b19
  · exact t15 h r0 r4 r5 r6 r11 r17 r18 b3 b8 b12 b19
theorem t12 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t13 h r0 r4 r5 r6 r11 r17 r18 b3
  · exact t16 h r0 r5 r6 r11 r17 r18 b3 b4
theorem t11 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1122832 h b4 b9 b13 b16 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x395632 h r4 r5 r6 r8 r11 r17 r18)
  exact f1x1573632 h b8 b9 b19 b20
end A5.App.FQuadSeven
