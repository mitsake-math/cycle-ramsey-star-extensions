import A5AppQuadSevenT151
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t214 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x409940 h r2 r4 r6 r8 r14 r17 r18)
  exact f1x557092 h b2 b5 b15 b19
theorem t213 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  exact f1x1115264 h b7 b10 b16 b20
theorem t212 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1572888 h b3 b4 b19 b20)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t213 h r0 r1 r4 r8 r11 r14 r17 r18 b3 b5 b10 b19 b20
  · exact t214 h r0 r4 r8 r11 r14 r17 r18 b1 b3 b5 b10 b19 b20
theorem t211 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  exact f1x1115264 h b7 b10 b16 b20
theorem t210 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b9:B 1 5) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x442449 h r0 r4 r6 r14 r15 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t209 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b9:B 1 5) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x1584 h b4 b5 b9 b10)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1573632 h b8 b9 b19 b20)
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t210 h r0 r3 r4 r6 r8 r11 r14 r17 r18 b5 b9 b10 b19 b20
  · exact t211 h r0 r3 r4 r8 r11 r14 r17 r18 b5 b6 b9 b10 b19 b20
theorem t208 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b1:B 0 2) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x1122 h b1 b5 b6 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x410188 h r2 r3 r6 r9 r14 r17 r18)
  exact f1x1114148 h b2 b5 b16 b20
theorem t207 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x442883 h r0 r1 r9 r14 r15 r17 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  exact f1x558208 h b7 b10 b15 b19
theorem t206 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t207 h r0 r1 r3 r9 r11 r14 r17 r18 b5 b10 b19 b20
  · exact t208 h r0 r3 r9 r11 r14 r17 r18 b1 b5 b10 b19 b20
theorem t205 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t206 h r0 r3 r9 r11 r14 r17 r18 b5 b10 b19 b20
  · exact t209 h r0 r3 r11 r14 r17 r18 b5 b9 b10 b19 b20
theorem t204 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1704992 h b5 b10 b17 b19 b20)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t205 h r0 r3 r11 r14 r17 r18 b5 b10 b19 b20
  · exact t212 h r0 r11 r14 r17 r18 b3 b5 b10 b19 b20
theorem t203 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b5:B 0 6) (b10:B 1 6) (b15:B 3 4) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x557092 h b2 b5 b15 b19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1329413 h r0 r2 r8 r11 r14 r18 r20)
  exact f1x165120 h b8 b10 b15 b17
end A5.App.FQuadSeven
