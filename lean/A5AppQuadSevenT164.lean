import A5AppQuadSevenT163
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t70 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b12:B 2 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x13056 h b8 b9 b12 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t69 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1057856 h b6 b10 b13 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  exact f1x1573632 h b8 b9 b19 b20
theorem t68 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t69 h r0 r5 r7 r11 r12 r14 r18 b6 b8 b9 b10
  · exact t70 h r0 r5 r7 r11 r14 r18 b6 b8 b9 b10 b12
theorem t67 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x13056 h b8 b9 b12 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x796833 h r0 r5 r7 r11 r13 r18 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x319649 h r0 r5 r7 r13 r14 r15 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  exact f1x561416 h b3 b8 b12 b15 b19
theorem t66 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x269488 h r4 r5 r7 r10 r11 r12 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x594 h b1 b4 b6 b9)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x792 h b3 b4 b8 b9)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x273576 h r3 r5 r7 r10 r11 r13 r18)
  exact f1x1122832 h b4 b9 b13 b16 b20
theorem t65 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t66 h r0 r5 r7 r10 r11 r12 r14 r18 b6 b8 b9
  · exact t67 h r0 r5 r7 r10 r11 r14 r18 b6 b8 b9 b12
theorem t64 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t65 h r0 r5 r7 r10 r11 r14 r18 b6 b8 b9
  · exact t68 h r0 r5 r7 r11 r14 r18 b6 b8 b9 b10
theorem t63 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x281256 h r3 r5 r7 r9 r11 r14 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x330 h b1 b3 b6 b8)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x789154 h r1 r5 r7 r9 r11 r18 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x561416 h b3 b8 b12 b15 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  exact f1x1671168 h b15 b16 b19 b20
theorem t62 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b8:B 1 4) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t63 h r0 r5 r7 r9 r11 r14 r18 b6 b8
  · exact t64 h r0 r5 r7 r11 r14 r18 b6 b8 b9
theorem t61 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1057856 h b6 b10 b13 b20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1122832 h b4 b9 b13 b16 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x281256 h r3 r5 r7 r9 r11 r14 r18)
  exact f1x98328 h b3 b4 b15 b16
theorem t60 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r20:R 5 6) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1317025 h r0 r5 r7 r11 r12 r18 r20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1329289 h r0 r3 r7 r11 r14 r18 r20)
  exact f1x12312 h b3 b4 b12 b13
theorem t59 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t60 h r0 r5 r7 r8 r11 r14 r18 r20 b4 b6 b13 b16
  · exact t61 h r0 r5 r7 r8 r11 r14 r18 b4 b6 b13 b16 b20
end A5.App.FQuadSeven
