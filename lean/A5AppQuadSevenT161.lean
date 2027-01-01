import A5AppQuadSevenT160
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t106 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) (b12:B 2 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  exact f1x21760 h b8 b10 b12 b14
theorem t105 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x596513 h r0 r5 r9 r11 r12 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73920 h b6 b7 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x567841 h r0 r5 r9 r11 r13 r15 r19)
  exact f1x165120 h b8 b10 b15 b17
theorem t104 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t105 h r0 r5 r9 r11 r12 r18 r19 b6 b7 b8 b10
  · exact t106 h r0 r5 r9 r11 r18 r19 b6 b7 b8 b10 b12
theorem t103 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t104 h r0 r5 r9 r11 r18 r19 b6 b7 b8 b10
  · exact t107 h r0 r5 r9 r11 r18 b6 b7 b8 b10 b19
theorem t102 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x44584 h r3 r5 r9 r10 r11 r13 r15)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t101 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x73256 h r3 r5 r9 r10 r11 r12 r16)
  exact f1x229508 h b2 b7 b15 b16 b17
theorem t100 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t101 h r0 r5 r9 r10 r11 r12 r18 b6 b7 b8
  · exact t102 h r0 r5 r9 r10 r11 r18 b6 b7 b8 b12
theorem t99 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t100 h r0 r5 r9 r10 r11 r18 b6 b7 b8
  · exact t103 h r0 r5 r9 r11 r18 b6 b7 b8 b10
theorem t98 (r0:R 0 1) (r5:R 0 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t99 h r0 r5 r9 r11 r18 b6 b7 b8
  · exact t108 h r0 r5 r11 r18 b6 b7 b8 b9
theorem t97 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1057856 h b6 b10 b13 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  exact f1x1180288 h b7 b9 b17 b20
theorem t96 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (r20:R 5 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x346401 h r0 r5 r8 r11 r14 r16 r18)
  exact f1x26112 h b9 b10 b13 b14
theorem t95 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (r20:R 5 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1091873 h r0 r5 r8 r11 r13 r15 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1120545 h r0 r5 r8 r11 r12 r16 r20)
  exact f1x198144 h b9 b10 b16 b17
end A5.App.FQuadSeven
