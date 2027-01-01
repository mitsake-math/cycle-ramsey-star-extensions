import A5AppQuadSevenT92
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t922 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  exact f1x26112 h b9 b10 b13 b14
theorem t921 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x110592 h b12 b13 b15 b16)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x575488 h b11 b14 b15 b19)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t922 h r0 r1 r2 r6 r16 r17 r18 r19 b11 b12 b13 b14 b15
  · exact t923 h r0 r1 r6 r16 r17 r18 r19 b2 b11 b12 b13 b14 b15
theorem t920 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b4:B 0 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  exact f1x26112 h b9 b10 b13 b14
theorem t919 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b20:B 5 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x721234 h r1 r4 r6 r8 r16 r17 r19)
  exact f1x6528 h b7 b8 b11 b12
theorem t918 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b20:B 5 6) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x1132544 h b11 b14 b16 b20)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x1189888 h b11 b13 b17 b20)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1331200 h b12 b14 b18 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x1585152 h b12 b13 b19 b20)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t919 h r0 r1 r4 r6 r15 r16 r17 r18 r19 b11 b12 b13 b14 b20
  · exact t920 h r0 r1 r6 r15 r16 r17 r18 r19 b4 b11 b12 b13 b14 b20
theorem t917 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  exact f1x10880 h b7 b9 b11 b13
theorem t916 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r6:R 1 2) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  exact f1x21760 h b8 b10 b12 b14
theorem t915 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x221184 h b13 b14 b16 b17)
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t916 h r0 r1 r2 r6 r15 r17 r18 r20 b11 b12 b13 b14 b16
  · exact t917 h r0 r1 r6 r15 r17 r18 r20 b2 b11 b12 b13 b14 b16
theorem t914 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1442118 h r1 r2 r6 r8 r17 r18 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1344582 h r1 r2 r6 r10 r15 r18 r20)
  exact f1x21760 h b8 b10 b12 b14
theorem t913 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1441994 h r1 r3 r6 r7 r17 r18 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x1213002 h r1 r3 r6 r9 r15 r17 r20)
  exact f1x10880 h b7 b9 b11 b13
theorem t912 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r20:R 5 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x661504 h b11 b12 b17 b19)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x811008 h b13 b14 b18 b19)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t913 h r0 r1 r3 r6 r15 r16 r17 r18 r20 b11 b12 b13 b14 b19
  · exact t914 h r0 r1 r6 r15 r16 r17 r18 r20 b3 b11 b12 b13 b14 b19
theorem t911 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r15:R 3 4) (r16:R 3 5) (r19:R 4 6) (r20:R 5 6) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x1638602 h r1 r3 r6 r7 r16 r19 r20)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x1147978 h r1 r3 r6 r10 r15 r16 r20)
  exact f1x19584 h b7 b10 b11 b14
end A5.App.FQuadSeven
