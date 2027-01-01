import A5AppQuadSevenT57
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1342 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1343 h r1 r2 r4 r5 r7 r8 r12 b0 b3
  · exact t1360 h r1 r2 r4 r5 r7 r8 b0 b3 b12
theorem t1341 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1342 h r1 r2 r4 r5 r7 r8 b0 b3
  · exact t1377 h r1 r4 r5 r7 r8 b0 b2 b3
theorem t1340 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1341 h r1 r4 r5 r7 r8 b0 b3
  · exact t1396 h r1 r4 r7 r8 b0 b3 b5
theorem t1339 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1340 h r1 r4 r7 r8 b0 b3
  · exact t1421 h r1 r4 r7 b0 b3 b8
theorem t1338 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t1339 h r1 r4 r7 b0 b3
  · exact t1444 h r1 r7 b0 b3 b4
theorem t1337 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x1057856 h b6 b10 b13 b20)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x1065536 h b6 b9 b14 b20)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1857 h b0 b6 b8 b9 b10)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  exact f1x198144 h b9 b10 b16 b17
theorem t1336 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x1312000 h b8 b10 b18 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x1573632 h b8 b9 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x852194 h r1 r5 r6 r7 r16 r18 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x917714 h r1 r4 r6 r7 r17 r18 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t1335 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r17:R 3 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x410002 h r1 r4 r7 r8 r14 r17 r18)
  exact f1x1384960 h b9 b13 b16 b18 b20
theorem t1334 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) (b20:B 5 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x663892 h r2 r4 r6 r8 r13 r17 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t1333 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b16:B 3 5) (b20:B 5 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x66053 h b0 b2 b9 b16)
  have r17:R 3 6:=(h.co 3 6 (by decide)).resolve_right (fun b17 => f1x198144 h b9 b10 b16 b17)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1334 h r1 r2 r3 r4 r5 r6 r7 r8 r13 r17 b0 b9 b10 b16 b20
  · exact t1335 h r1 r2 r3 r4 r5 r6 r7 r8 r17 b0 b9 b10 b13 b16 b20
theorem t1332 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) (b20:B 5 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x26112 h b9 b10 b13 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  exact f1x1721344 h b10 b14 b17 b19 b20
theorem t1331 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r14:R 2 6) (r16:R 3 5) (b0:B 0 1) (b9:B 1 5) (b10:B 1 6) (b20:B 5 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x606610 h r1 r4 r7 r8 r14 r16 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x213336 h r3 r4 r6 r8 r14 r16 r17)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x344296 h r3 r5 r6 r7 r14 r16 r18)
  exact f1x787968 h b9 b10 b18 b19
end A5.App.FQuadSeven
