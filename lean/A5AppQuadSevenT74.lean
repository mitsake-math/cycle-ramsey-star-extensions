import A5AppQuadSevenT73
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1150 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r19:R 4 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1575562 h r1 r3 r7 r9 r11 r19 r20)
  exact f1x1312000 h b8 b10 b18 b20
theorem t1149 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x21760 h b8 b10 b12 b14)
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1150 h r1 r3 r5 r7 r9 r11 r14 r19 b0 b6 b8 b10 b12
  · exact t1151 h r1 r3 r5 r7 r9 r14 r19 b0 b6 b8 b10 b11 b12
theorem t1148 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x132101 h b0 b2 b10 b17)
  have r11:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b11 => f1x134208 h b6 b10 b11 b17)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1055400 h r3 r5 r7 r9 r11 r12 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1049617 h b0 b4 b10 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x531120 h r4 r5 r7 r9 r11 r12 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x540992 h b6 b8 b14 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x283300 h r2 r5 r7 r9 r12 r14 r18)
  exact f1x1312000 h b8 b10 b18 b20
theorem t1147 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r17:R 3 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x397986 h r1 r5 r7 r9 r12 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x144040 h r3 r5 r7 r9 r12 r13 r17)
  exact f1x270656 h b6 b8 b13 b18
theorem t1146 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1147 h r1 r3 r5 r7 r9 r12 r17 b0 b6 b8 b10
  · exact t1148 h r1 r3 r5 r7 r9 r12 b0 b6 b8 b10 b17
theorem t1145 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1146 h r1 r3 r5 r7 r9 r12 b0 b6 b8 b10
  · exact t1149 h r1 r3 r5 r7 r9 b0 b6 b8 b10 b12
theorem t1144 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x270656 h b6 b8 b13 b18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x312466 h r1 r4 r7 r10 r14 r15 r18)
  exact f1x30784 h b6 b11 b12 b13 b14
theorem t1143 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x565922 h r1 r5 r7 r9 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x173578 h r1 r3 r9 r10 r13 r15 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t1142 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x2117 h b0 b2 b6 b11)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x35136 h b6 b8 b11 b15)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1143 h r1 r2 r3 r5 r7 r9 r10 r13 r15 b0 b6 b8 b11 b12
  · exact t1144 h r1 r2 r3 r5 r7 r9 r10 r15 b0 b6 b8 b11 b12 b13
theorem t1141 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x270656 h b6 b8 b13 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x535704 h r3 r4 r7 r10 r11 r13 r19)
  exact f1x823552 h b8 b12 b15 b18 b19
theorem t1140 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1313930 h r1 r3 r7 r10 r11 r18 r20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x396810 h r1 r3 r9 r10 r11 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x281256 h r3 r5 r7 r9 r11 r14 r18)
  exact f1x540992 h b6 b8 b14 b19
theorem t1139 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1140 h r1 r3 r5 r7 r9 r10 r11 r18 b0 b6 b8 b12
  · exact t1141 h r1 r3 r5 r7 r9 r10 r11 b0 b6 b8 b12 b18
end A5.App.FQuadSeven
