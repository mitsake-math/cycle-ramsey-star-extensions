import A5AppQuadSevenT45
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1486 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1310760 h b3 b5 b18 b20)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1577606 h r1 r2 r7 r9 r12 r19 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  exact f1x12312 h b3 b4 b12 b13
theorem t1485 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x525321 h b0 b3 b10 b19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1049617 h b0 b4 b10 b20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  exact f1x24624 h b4 b5 b13 b14
theorem t1484 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x524577 h b0 b5 b8 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1572888 h b3 b4 b19 b20)
  have b12:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r12 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x1327494 h r1 r2 r7 r8 r14 r18 r20)
  exact f1x20520 h b3 b5 b12 b14
theorem t1483 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r10:R 1 6) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x853062 h r1 r2 r6 r10 r16 r18 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1049121 h b0 b5 b9 b20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x918086 h r1 r2 r6 r9 r17 r18 r19)
  exact f1x196656 h b4 b5 b16 b17
theorem t1482 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r10:R 1 6) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1483 h r1 r2 r7 r10 r18 r19 b0 b3 b4 b5
  · exact t1484 h r1 r2 r7 r10 r18 b0 b3 b4 b5 b19
theorem t1481 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1482 h r1 r2 r7 r10 r18 b0 b3 b4 b5
  · exact t1485 h r1 r2 r7 r18 b0 b3 b4 b5 b10
theorem t1480 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x61 h b0 b2 b3 b4 b5)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1481 h r1 r2 r7 r18 b0 b3 b4 b5
  · exact t1486 h r1 r2 r7 b0 b3 b4 b5 b18
theorem t1479 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1147234 h r1 r5 r6 r8 r15 r16 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x623202 h r1 r5 r6 r9 r15 r16 r19)
  exact f1x1572888 h b3 b4 b19 b20
theorem t1478 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1118626 h r1 r5 r7 r8 r12 r16 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x201506 h r1 r5 r8 r9 r12 r16 r17)
  exact f1x1179668 h b2 b4 b17 b20
theorem t1477 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b18:B 4 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x327692 h b2 b3 b16 b18)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1478 h r1 r5 r7 r8 r9 r12 r15 r16 b0 b2 b3 b4 b18
  · exact t1479 h r1 r5 r7 r8 r9 r15 r16 b0 b2 b3 b4 b12 b18
theorem t1476 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b12:B 2 4) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1572888 h b3 b4 b19 b20)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x1090822 h r1 r2 r8 r10 r13 r15 r20)
  exact f1x823304 h b3 b12 b15 b18 b19
theorem t1475 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r13:R 2 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x565922 h r1 r5 r7 r9 r13 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x664326 h r1 r2 r8 r9 r13 r17 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  exact f1x98328 h b3 b4 b15 b16
end A5.App.FQuadSeven
