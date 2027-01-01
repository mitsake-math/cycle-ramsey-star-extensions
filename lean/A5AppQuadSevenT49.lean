import A5AppQuadSevenT48
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1450 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r18:R 4 5) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x598434 h r1 r5 r7 r8 r13 r16 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1581446 h r1 r2 r7 r8 r13 r19 r20)
  exact f1x1049617 h b0 b4 b10 b20
theorem t1449 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t1450 h r1 r2 r5 r7 r8 r13 r18 r19 b0 b3 b4 b14 b17
  · exact t1451 h r1 r2 r5 r7 r8 r13 r18 b0 b3 b4 b14 b17 b19
theorem t1448 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1449 h r1 r2 r5 r7 r8 r13 r18 b0 b3 b4
  · exact t1452 h r1 r2 r5 r7 r8 r18 b0 b3 b4 b13
theorem t1447 (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1448 h r1 r2 r5 r7 r8 r18 b0 b3 b4
  · exact t1453 h r1 r2 r5 r7 r18 b0 b3 b4 b8
theorem t1446 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t1447 h r1 r2 r5 r7 r18 b0 b3 b4
  · exact t1458 h r1 r5 r7 r18 b0 b2 b3 b4
theorem t1445 (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1446 h r1 r5 r7 r18 b0 b3 b4
  · exact t1469 h r1 r5 r7 b0 b3 b4 b18
theorem t1444 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t1445 h r1 r5 r7 b0 b3 b4
  · exact t1480 h r1 r7 b0 b3 b4 b5
theorem t1443 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x4169 h b0 b3 b6 b12)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x790792 h b3 b8 b12 b18 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b15 => f1x561416 h b3 b8 b12 b15 b19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1343714 h r1 r5 r6 r7 r15 r18 r20)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x427090 h r1 r4 r6 r10 r15 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x304290 h r1 r5 r7 r10 r13 r15 r18)
  exact f1x1585152 h b12 b13 b19 b20
theorem t1442 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x33029 h b0 b2 b8 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x819464 h b3 b8 b15 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x332962 h r1 r5 r7 r10 r12 r16 r18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315974 h r1 r2 r7 r10 r12 r18 r20)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1441 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b19:B 4 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1086610 h r1 r4 r7 r10 r12 r15 r20)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x46256 h r4 r5 r7 r10 r12 r13 r15)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x1573632 h b8 b9 b19 b20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x103970 h r1 r5 r9 r10 r12 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x169490 h r1 r4 r9 r10 r12 r15 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x53936 h r4 r5 r7 r9 r12 r14 r15)
  exact f1x221184 h b13 b14 b16 b17
theorem t1440 (r1:R 0 2) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b19:B 4 6) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t1441 h r1 r4 r5 r7 r10 r12 r15 b0 b3 b8 b19
  · exact t1442 h r1 r4 r5 r7 r10 r12 b0 b3 b8 b15 b19
theorem t1439 (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (b0:B 0 1) (b3:B 0 4) (b8:B 1 4) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x524577 h b0 b5 b8 b19)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x525321 h b0 b3 b10 b19)
  rcases h.co 2 4 (by decide) with r12|b12
  · exact t1440 h r1 r4 r5 r7 r10 r12 b0 b3 b8 b19
  · exact t1443 h r1 r4 r5 r7 r10 b0 b3 b8 b12 b19
end A5.App.FQuadSeven
