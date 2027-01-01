import A5AppQuadStarT80
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t218 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b5:B 0 6) (b9:B 1 5) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164938 h r1 r3 r6 r10 r15 r17)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x221184 h b13 b14 b16 b17)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x52233 h r0 r3 r10 r11 r14 r15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x50314 h r1 r3 r7 r10 r14 r15)
  exact f1x131233 h b0 b5 b7 b17
theorem t217 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x35416 h r3 r4 r6 r9 r11 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x35944 h r3 r5 r6 r10 r11 r15)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x13056 h b8 b9 b12 b13)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t218 h r1 r3 r4 r6 r8 r10 r11 r15 b5 b9 b12 b13 b16 b18
  · exact t219 h r3 r4 r6 r8 r10 r11 r15 b1 b5 b9 b12 b13 b16 b18
theorem t216 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t217 h r3 r4 r6 r10 r11 r15 b12 b13 b16 b18
  · exact t220 h r3 r4 r10 r11 r15 b6 b12 b13 b16 b18
theorem t215 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b7:B 1 3) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x221184 h b13 b14 b16 b17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x19724 h r2 r3 r8 r10 r11 r14)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x22040 h r3 r4 r9 r10 r12 r14)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x66053 h b0 b2 b9 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x52233 h r0 r3 r10 r11 r14 r15)
  exact f1x295552 h b7 b9 b15 b18
theorem t214 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (b7:B 1 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x138249 h r0 r3 r10 r11 r12 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x134410 h r1 r3 r8 r10 r11 r17)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x136268 h r2 r3 r6 r10 r12 r17)
  exact f1x73734 h b1 b2 b13 b16
theorem t213 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b7:B 1 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x73920 h b6 b7 b13 b16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x328064 h b7 b8 b16 b18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t214 h r3 r4 r6 r8 r10 r11 r12 r17 b7 b13 b16 b18
  · exact t215 h r3 r4 r6 r8 r10 r11 r12 b7 b13 b16 b17 b18
theorem t212 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b0:B 0 1) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x8707 h b0 b1 b9 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x527498 h r1 r3 r7 r10 r11 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x21644 h r2 r3 r7 r10 r12 r14)
  exact f1x811008 h b13 b14 b18 b19
theorem t211 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x138249 h r0 r3 r10 r11 r12 r17)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x221184 h b13 b14 b16 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542857 h r0 r3 r7 r11 r14 r19)
  exact f1x983040 h b16 b17 b18 b19
theorem t210 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x6808 h r3 r4 r7 r9 r11 r12)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x7336 h r3 r5 r7 r10 r11 r12)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t211 h r0 r3 r4 r7 r10 r11 r12 b5 b9 b13 b16 b18
  · exact t212 h r3 r4 r7 r10 r11 r12 b0 b5 b9 b13 b16 b18
theorem t209 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t210 h r3 r4 r7 r10 r11 r12 b13 b16 b18
  · exact t213 h r3 r4 r10 r11 r12 b7 b13 b16 b18
theorem t208 (r3:R 0 4) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t209 h r3 r4 r10 r11 r12 b13 b16 b18
  · exact t216 h r3 r4 r10 r11 b12 b13 b16 b18
theorem t207 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t208 h r3 r4 r10 r11 b13 b16 b18
  · exact t221 h r4 r10 r11 b3 b13 b16 b18
end A5.App.FQuadStar
