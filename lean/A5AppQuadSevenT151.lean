import A5AppQuadSevenT150
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t226 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1590304 h b5 b10 b14 b19 b20)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t227 h r0 r11 r12 r17 r18 r20 b5 b10 b14 b19
  · exact t230 h r0 r11 r17 r18 r20 b5 b10 b12 b14 b19
theorem t225 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b13:B 2 5) (b14:B 2 6) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1056802 h b1 b5 b13 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  exact f1x26112 h b9 b10 b13 b14
theorem t224 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  exact f1x1064978 h b1 b4 b14 b20
theorem t223 (r0:R 0 1) (r1:R 0 2) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b20:B 5 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x1065536 h b6 b9 b14 b20
theorem t222 (r0:R 0 1) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b20:B 5 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t223 h r0 r1 r11 r13 r17 r18 r19 b5 b10 b14 b20
  · exact t224 h r0 r11 r13 r17 r18 r19 b1 b5 b10 b14 b20
theorem t221 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b20:B 5 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t222 h r0 r11 r13 r17 r18 r19 b5 b10 b14 b20
  · exact t225 h r0 r11 r17 r18 r19 b5 b10 b13 b14 b20
theorem t220 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x919633 h r0 r4 r6 r11 r17 r18 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1584 h b4 b5 b9 b10)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  exact f1x62 h b1 b2 b3 b4 b5
theorem t219 (r0:R 0 1) (r1:R 0 2) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1444099 h r0 r1 r8 r11 r17 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x1443913 h r0 r3 r6 r11 r17 r18 r20)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1584 h b4 b5 b9 b10)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1579153 h r0 r4 r7 r11 r12 r19 r20)
  exact f1x1984 h b6 b7 b8 b9 b10
theorem t218 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t219 h r0 r1 r11 r17 r18 r19 r20 b5 b10 b14
  · exact t220 h r0 r11 r17 r18 r19 r20 b1 b5 b10 b14
theorem t217 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t218 h r0 r11 r17 r18 r19 r20 b5 b10 b14
  · exact t221 h r0 r11 r17 r18 r19 b5 b10 b14 b20
theorem t216 (r0:R 0 1) (r11:R 2 3) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t217 h r0 r11 r17 r18 r19 b5 b10 b14
  · exact t226 h r0 r11 r17 r18 b5 b10 b14 b19
theorem t215 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t216 h r0 r11 r17 r18 b5 b10 b14
  · exact t231 h r0 r11 r18 b5 b10 b14 b17
end A5.App.FQuadSeven
