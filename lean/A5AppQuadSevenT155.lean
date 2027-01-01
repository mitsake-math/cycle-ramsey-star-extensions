import A5AppQuadSevenT154
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t178 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t179 h r0 r11 r14 r17 r18 r19 r20 b5 b10
  · exact t182 h r0 r11 r14 r17 r18 r19 b5 b10 b20
theorem t177 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t178 h r0 r11 r14 r17 r18 r19 b5 b10
  · exact t185 h r0 r11 r14 r18 r19 b5 b10 b17
theorem t176 (r0:R 0 1) (r11:R 2 3) (r14:R 2 6) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t177 h r0 r11 r14 r18 r19 b5 b10
  · exact t194 h r0 r11 r14 r18 b5 b10 b19
theorem t175 (r0:R 0 1) (r11:R 2 3) (r18:R 4 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t176 h r0 r11 r14 r18 b5 b10
  · exact t215 h r0 r11 r18 b5 b10 b14
theorem t174 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x528418 h b1 b5 b12 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  exact f1x655372 h b2 b3 b17 b19
theorem t173 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b12:B 2 4) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x36870 h b1 b2 b12 b15)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x314385 h r0 r4 r10 r11 r14 r15 r18)
  exact f1x20520 h b3 b5 b12 b14
theorem t172 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x400401 h r0 r4 r10 r11 r12 r17 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x597009 h r0 r4 r10 r11 r12 r16 r19)
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x73734 h b1 b2 b13 b16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x568337 h r0 r4 r10 r11 r13 r15 r19)
  exact f1x163880 h b3 b5 b15 b17
theorem t171 (r0:R 0 1) (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t172 h r0 r4 r10 r11 r12 r18 r19 b1 b2 b3 b5
  · exact t173 h r0 r4 r10 r11 r18 r19 b1 b2 b3 b5 b12
theorem t170 (r0:R 0 1) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x62 h b1 b2 b3 b4 b5)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t171 h r0 r4 r10 r11 r18 r19 b1 b2 b3 b5
  · exact t174 h r0 r4 r10 r11 r18 b1 b2 b3 b5 b19
theorem t169 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b20:B 5 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1056802 h b1 b5 b13 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x404489 h r0 r3 r10 r11 r13 r17 r18)
  exact f1x1179668 h b2 b4 b17 b20
theorem t168 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r18:R 4 5) (r20:R 5 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x73734 h b1 b2 b13 b16)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x347145 h r0 r3 r10 r11 r14 r16 r18)
  exact f1x24624 h b4 b5 b13 b14
theorem t167 (r0:R 0 1) (r3:R 0 4) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (r20:R 5 6) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x404489 h r0 r3 r10 r11 r13 r17 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1092617 h r0 r3 r10 r11 r13 r15 r20)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x1121289 h r0 r3 r10 r11 r12 r16 r20)
  exact f1x196656 h b4 b5 b16 b17
end A5.App.FQuadSeven
