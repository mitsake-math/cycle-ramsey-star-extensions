import A5AppQuadSevenT153
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t190 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t191 h r0 r2 r11 r14 r16 r18 r19 b5 b10 b17 b20
  · exact t192 h r0 r11 r14 r16 r18 r19 b2 b5 b10 b17 b20
theorem t189 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) (b20:B 5 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t190 h r0 r11 r14 r16 r18 r19 b5 b10 b17 b20
  · exact t193 h r0 r11 r14 r18 r19 b5 b10 b16 b17 b20
theorem t188 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x805009 h r0 r4 r7 r11 r14 r18 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x163880 h b3 b5 b15 b17)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x1360003 h r0 r1 r7 r14 r15 r18 r20)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t187 (r0:R 0 1) (r2:R 0 3) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1329413 h r0 r2 r8 r11 r14 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x805381 h r0 r2 r9 r11 r14 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1584 h b4 b5 b9 b10)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x165120 h b8 b10 b15 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1607761 h r0 r4 r6 r11 r15 r19 r20)
  exact f1x1984 h b6 b7 b8 b9 b10
theorem t186 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t187 h r0 r2 r11 r14 r18 r19 r20 b5 b10 b17
  · exact t188 h r0 r11 r14 r18 r19 r20 b2 b5 b10 b17
theorem t185 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b17:B 3 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t186 h r0 r11 r14 r18 r19 r20 b5 b10 b17
  · exact t189 h r0 r11 r14 r18 r19 b5 b10 b17 b20
theorem t184 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b20:B 5 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x805381 h r0 r2 r9 r11 r14 r18 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1056802 h b1 b5 b13 b20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t183 (r0:R 0 1) (r4:R 0 5) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b20:B 5 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x805009 h r0 r4 r7 r11 r14 r18 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1057856 h b6 b10 b13 b20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x418053 h r0 r2 r8 r13 r14 r17 r18)
  exact f1x1984 h b6 b7 b8 b9 b10
theorem t182 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b20:B 5 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t183 h r0 r4 r11 r14 r17 r18 r19 b5 b10 b20
  · exact t184 h r0 r11 r14 r17 r18 r19 b4 b5 b10 b20
theorem t181 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1329413 h r0 r2 r8 r11 r14 r18 r20)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t180 (r0:R 0 1) (r1:R 0 2) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  exact f1x1984 h b6 b7 b8 b9 b10
theorem t179 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t180 h r0 r1 r11 r14 r17 r18 r19 r20 b5 b10
  · exact t181 h r0 r11 r14 r17 r18 r19 r20 b1 b5 b10
end A5.App.FQuadSeven
