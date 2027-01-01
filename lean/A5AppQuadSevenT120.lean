import A5AppQuadSevenT119
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t598 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (b11:B 2 3) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t599 h r0 r2 r12 r14 r16 b11 b15 b17
  · exact t610 h r0 r12 r14 r16 b2 b11 b15 b17
theorem t597 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x396 h b2 b3 b7 b8)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have r9:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x475395 h r0 r1 r8 r14 r16 r17 r18)
  exact f1x294932 h b2 b4 b15 b18
theorem t596 (r0:R 0 1) (r3:R 0 4) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  exact f1x295552 h b7 b9 b15 b18
theorem t595 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t596 h r0 r3 r12 r14 r16 r17 b2 b7 b11 b15
  · exact t597 h r0 r12 r14 r16 r17 b2 b3 b7 b11 b15
theorem t594 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x294932 h b2 b4 b15 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x725073 h r0 r4 r6 r12 r16 r17 r19)
  exact f1x819464 h b3 b8 b15 b18 b19
theorem t593 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x868483 h r0 r1 r7 r14 r16 r18 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t592 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t593 h r0 r1 r7 r12 r14 r16 r17 r18 b2 b3 b11 b15
  · exact t594 h r0 r1 r7 r12 r14 r16 r17 b2 b3 b11 b15 b18
theorem t591 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b9:B 1 5) (b11:B 2 3) (b15:B 3 4) (b18:B 4 5) (b20:B 5 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x294932 h b2 b4 b15 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x217361 h r0 r4 r8 r12 r14 r16 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x87192 h r3 r4 r7 r10 r12 r14 r16)
  exact f1x1312000 h b8 b10 b18 b20
theorem t590 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b9:B 1 5) (b11:B 2 3) (b15:B 3 4) (b20:B 5 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x348321 h r0 r5 r7 r12 r14 r16 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r13 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  exact f1x10260 h b2 b4 b11 b13
theorem t589 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1134729 h r0 r3 r7 r12 r14 r16 r20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x217609 h r0 r3 r9 r12 r14 r16 r17)
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t590 h r0 r3 r7 r12 r14 r16 r17 r18 b2 b9 b11 b15 b20
  · exact t591 h r0 r3 r7 r12 r14 r16 r17 b2 b9 b11 b15 b18 b20
theorem t588 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t589 h r0 r3 r7 r12 r14 r16 r17 b2 b11 b15
  · exact t592 h r0 r7 r12 r14 r16 r17 b2 b3 b11 b15
theorem t587 (r0:R 0 1) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t588 h r0 r7 r12 r14 r16 r17 b2 b11 b15
  · exact t595 h r0 r12 r14 r16 r17 b2 b7 b11 b15
end A5.App.FQuadSeven
