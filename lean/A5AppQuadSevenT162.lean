import A5AppQuadSevenT161
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t94 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (r20:R 5 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t95 h r0 r5 r8 r11 r13 r18 r20 b6 b7 b9 b10
  · exact t96 h r0 r5 r8 r11 r18 r20 b6 b7 b9 b10 b13
theorem t93 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t94 h r0 r5 r8 r11 r18 r20 b6 b7 b9 b10
  · exact t97 h r0 r5 r8 r11 r18 b6 b7 b9 b10 b20
theorem t92 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x346401 h r0 r5 r8 r11 r14 r16 r18)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x73008 h r4 r5 r8 r10 r11 r12 r16)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t91 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x44336 h r4 r5 r8 r10 r11 r13 r15)
  exact f1x229508 h b2 b7 b15 b16 b17
theorem t90 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t91 h r0 r5 r8 r10 r11 r13 r18 b6 b7 b9
  · exact t92 h r0 r5 r8 r10 r11 r18 b6 b7 b9 b13
theorem t89 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t90 h r0 r5 r8 r10 r11 r18 b6 b7 b9
  · exact t93 h r0 r5 r8 r11 r18 b6 b7 b9 b10
theorem t88 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x403745 h r0 r5 r8 r11 r13 r17 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x920067 h r0 r1 r9 r11 r17 r18 r19)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t87 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x346401 h r0 r5 r8 r11 r14 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73920 h b6 b7 b13 b16)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x805381 h r0 r2 r9 r11 r14 r18 r19)
  exact f1x229508 h b2 b7 b15 b16 b17
theorem t86 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) (b10:B 1 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t87 h r0 r5 r8 r9 r11 r14 r18 b6 b7 b10
  · exact t88 h r0 r5 r8 r9 r11 r18 b6 b7 b10 b14
theorem t85 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b6:B 1 2) (b7:B 1 3) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x273700 h r2 r5 r8 r10 r11 r13 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x313889 h r0 r5 r9 r11 r14 r15 r18)
  exact f1x28738 h b1 b6 b12 b13 b14
theorem t84 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x298530 h r1 r5 r9 r10 r11 r15 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x331042 h r1 r5 r8 r10 r11 r16 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x399905 h r0 r5 r9 r11 r12 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x269860 h r2 r5 r9 r10 r11 r12 r18)
  exact f1x229508 h b2 b7 b15 b16 b17
theorem t83 (r0:R 0 1) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t84 h r0 r1 r5 r8 r9 r10 r11 r18 b6 b7
  · exact t85 h r0 r5 r8 r9 r10 r11 r18 b1 b6 b7
end A5.App.FQuadSeven
