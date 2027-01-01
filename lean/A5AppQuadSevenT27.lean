import A5AppQuadSevenT26
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1714 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x90536 h r3 r5 r7 r8 r13 r14 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide)).resolve_left (fun r17 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t1713 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t1714 h r2 r3 r4 r5 r6 r7 r8 r13 r14 b0 b1 b12
  · exact t1715 h r2 r3 r4 r5 r6 r7 r8 r13 b0 b1 b12 b14
theorem t1712 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b1:B 0 2) (b12:B 2 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x4355 h b0 b1 b8 b12)
  rcases h.co 2 5 (by decide) with r13|b13
  · exact t1713 h r2 r3 r4 r5 r6 r7 r8 r13 b0 b1 b12
  · exact t1720 h r2 r3 r4 r5 r6 r7 r8 b0 b1 b12 b13
theorem t1711 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) (b18:B 4 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1312000 h b8 b10 b18 b20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1577172 h r2 r4 r6 r7 r12 r19 r20)
  exact f1x787968 h b9 b10 b18 b19
theorem t1710 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b1:B 0 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x794852 h r2 r5 r6 r7 r13 r18 r19)
  exact f1x1573632 h b8 b9 b19 b20
theorem t1709 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b8:B 1 4) (b9:B 1 5) (b10:B 1 6) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t1710 h r2 r3 r4 r5 r6 r7 r12 r13 r14 r18 b0 b1 b8 b9 b10
  · exact t1711 h r2 r3 r4 r5 r6 r7 r12 r13 r14 b0 b1 b8 b9 b10 b18
theorem t1708 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1061284 h r2 r5 r7 r8 r12 r13 r20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x287140 h r2 r5 r7 r8 r13 r14 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x549268 h r2 r4 r7 r8 r13 r14 r19)
  exact f1x787968 h b9 b10 b18 b19
theorem t1707 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) (b10:B 1 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x17411 h b0 b1 b10 b14)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t1708 h r2 r3 r4 r5 r6 r7 r8 r12 r13 r14 b0 b1 b9 b10
  · exact t1709 h r2 r3 r4 r5 r6 r7 r12 r13 r14 b0 b1 b8 b9 b10
theorem t1706 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x537748 h r2 r4 r7 r10 r12 r13 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1062028 h r2 r3 r7 r10 r12 r13 r20)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x79016 h r3 r5 r7 r10 r12 r13 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r15 => f0x46256 h r4 r5 r7 r10 r12 r13 r15)
  exact f1x1671168 h b15 b16 b19 b20
theorem t1705 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b9:B 1 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b13 => f1x8707 h b0 b1 b9 b13)
  rcases h.co 1 6 (by decide) with r10|b10
  · exact t1706 h r2 r3 r4 r5 r6 r7 r10 r12 r13 b0 b1 b9
  · exact t1707 h r2 r3 r4 r5 r6 r7 r12 r13 b0 b1 b9 b10
theorem t1704 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1132544 h b11 b14 b16 b20)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x1315044 h r2 r5 r6 r7 r12 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x1577172 h r2 r4 r6 r7 r12 r19 r20)
  exact f1x811008 h b13 b14 b18 b19
theorem t1703 (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r10:R 1 6) (r12:R 2 4) (r16:R 3 5) (b0:B 0 1) (b1:B 0 2) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x594532 h r2 r5 r6 r9 r12 r16 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x332900 h r2 r5 r6 r10 r12 r16 r18)
  exact f1x811008 h b13 b14 b18 b19
end A5.App.FQuadSeven
