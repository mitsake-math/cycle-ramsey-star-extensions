import A5AppQuadSevenT99
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t838 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r15:R 3 4) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t839 h r0 r1 r10 r13 r15 b6 b11 b12 b14
  · exact t842 h r0 r1 r13 r15 b6 b10 b11 b12 b14
theorem t837 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1132544 h b11 b14 b16 b20)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1613955 h r0 r1 r7 r13 r15 r19 r20)
  exact f1x198788 h b2 b7 b11 b16 b17
theorem t836 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x631811 h r0 r1 r10 r13 r15 r16 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1613893 h r0 r2 r6 r13 r15 r19 r20)
  exact f1x1197088 h b5 b10 b14 b17 b20
theorem t835 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t836 h r0 r1 r6 r13 r15 r16 r19 b11 b12 b14 b17
  · exact t837 h r0 r1 r6 r13 r15 r19 b11 b12 b14 b16 b17
theorem t834 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x333824 h b11 b12 b16 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1331200 h b12 b14 b18 b20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1220867 h r0 r1 r8 r13 r15 r17 r20)
  exact f1x790792 h b3 b8 b12 b18 b19
theorem t833 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x435203 h r0 r1 r10 r13 r15 r17 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x18468 h b2 b5 b11 b14)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x20520 h b3 b5 b12 b14)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1220681 h r0 r3 r6 r13 r15 r17 r20)
  exact f1x1590304 h b5 b10 b14 b19 b20
theorem t832 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b19:B 4 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t833 h r0 r1 r6 r13 r15 r17 r18 b11 b12 b14 b19
  · exact t834 h r0 r1 r6 r13 r15 r17 b11 b12 b14 b18 b19
theorem t831 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x434273 h r0 r5 r6 r13 r15 r17 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x18468 h b2 b5 b11 b14
theorem t830 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x630881 h r0 r5 r6 r13 r15 r16 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  exact f1x20520 h b3 b5 b12 b14
theorem t829 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t830 h r0 r1 r6 r13 r15 r16 r17 r19 b11 b12 b14
  · exact t831 h r0 r1 r6 r13 r15 r17 r19 b11 b12 b14 b16
theorem t828 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t829 h r0 r1 r6 r13 r15 r17 r19 b11 b12 b14
  · exact t832 h r0 r1 r6 r13 r15 r17 b11 b12 b14 b19
theorem t827 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r13:R 2 5) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) : False:=by
  rcases h.co 3 6 (by decide) with r17|b17
  · exact t828 h r0 r1 r6 r13 r15 r17 b11 b12 b14
  · exact t835 h r0 r1 r6 r13 r15 b11 b12 b14 b17
end A5.App.FQuadSeven
