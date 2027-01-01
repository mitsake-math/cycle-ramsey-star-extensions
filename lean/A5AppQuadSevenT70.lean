import A5AppQuadSevenT69
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1198 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x396810 h r1 r3 r9 r10 r11 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x138776 h r3 r4 r9 r10 r11 r12 r17)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1199 h r1 r3 r4 r7 r9 r10 r11 r17 r19 b0 b2 b5 b12 b18
  · exact t1200 h r1 r3 r4 r7 r9 r10 r11 r17 b0 b2 b5 b12 b18 b19
theorem t1197 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 2 3 (by decide) with r11|b11
  · exact t1198 h r1 r3 r4 r7 r9 r10 r11 r17 b0 b2 b5
  · exact t1201 h r1 r3 r4 r7 r9 r10 r17 b0 b2 b5 b11
theorem t1196 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t1197 h r1 r3 r4 r7 r9 r10 r17 b0 b2 b5
  · exact t1202 h r1 r3 r4 r7 r9 r10 b0 b2 b5 b17
theorem t1195 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b2:B 0 3) (b5:B 0 6) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1196 h r1 r3 r4 r7 r9 r10 b0 b2 b5
  · exact t1209 h r1 r3 r7 r9 r10 b0 b2 b4 b5
theorem t1194 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x606982 h r1 r2 r8 r9 r14 r16 r19)
  exact f1x1384464 h b4 b13 b16 b18 b20
theorem t1193 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b20:B 5 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x345226 h r1 r3 r7 r10 r14 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x312838 h r1 r2 r9 r10 r14 r15 r18)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x410250 h r1 r3 r7 r9 r14 r17 r18)
  exact f1x196656 h b4 b5 b16 b17
theorem t1192 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b20:B 5 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1193 h r1 r2 r3 r6 r7 r9 r10 r14 r18 b0 b4 b5 b13 b20
  · exact t1194 h r1 r2 r3 r6 r7 r9 r10 r14 b0 b4 b5 b13 b18 b20
theorem t1191 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) (b20:B 5 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x786480 h b4 b5 b18 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x402694 h r1 r2 r8 r10 r13 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x287884 h r2 r3 r7 r10 r13 r14 r18)
  exact f1x1720352 h b5 b14 b17 b19 b20
theorem t1190 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b20:B 5 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x664202 h r1 r3 r7 r9 r13 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x566790 h r1 r2 r9 r10 r13 r15 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x599178 h r1 r3 r7 r10 r13 r16 r19)
  exact f1x196656 h b4 b5 b16 b17
theorem t1189 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r13:R 2 5) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b20:B 5 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1190 h r1 r2 r3 r7 r9 r10 r13 r19 b0 b4 b5 b20
  · exact t1191 h r1 r2 r3 r7 r9 r10 r13 b0 b4 b5 b19 b20
theorem t1188 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b20:B 5 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1189 h r1 r2 r3 r7 r9 r10 r13 b0 b4 b5 b20
  · exact t1192 h r1 r2 r3 r7 r9 r10 b0 b4 b5 b13 b20
theorem t1187 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r20:R 5 6) (b0:B 0 1) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x24624 h b4 b5 b13 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1098378 h r1 r3 r7 r9 r14 r15 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1327308 h r2 r3 r6 r7 r14 r18 r20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1069708 h r2 r3 r7 r9 r12 r14 r20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1130890 h r1 r3 r7 r8 r14 r16 r20)
  exact f1x110592 h b12 b13 b15 b16
end A5.App.FQuadSeven
