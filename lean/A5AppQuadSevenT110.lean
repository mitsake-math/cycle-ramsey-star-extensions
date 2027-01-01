import A5AppQuadSevenT109
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t718 (r0:R 0 1) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b2:B 0 3) (b3:B 0 4) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x327692 h b2 b3 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1446019 h r0 r1 r7 r12 r17 r18 r20)
  exact f1x1671168 h b15 b16 b19 b20
theorem t717 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192073 h r0 r3 r7 r12 r13 r17 r20)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x1114148 h b2 b5 b16 b20)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x144040 h r3 r5 r7 r9 r12 r13 r17)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x401640 h r3 r5 r6 r7 r13 r17 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x294932 h b2 b4 b15 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x667793 h r0 r4 r7 r12 r13 r17 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t716 (r0:R 0 1) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b2:B 0 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x100484 h b2 b7 b11 b15 b16)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t717 h r0 r3 r7 r12 r13 r17 b2 b11 b15 b16
  · exact t718 h r0 r7 r12 r13 r17 b2 b3 b11 b15 b16
theorem t715 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b7:B 1 3) (b8:B 1 4) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1445957 h r0 r2 r6 r12 r17 r18 r20)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x1671168 h b15 b16 b19 b20
theorem t714 (r0:R 0 1) (r2:R 0 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  have r10:R 1 6:=(h.co 1 6 (by decide)).resolve_right (fun b10 => f1x1115264 h b7 b10 b16 b20)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x144660 h r2 r4 r8 r10 r12 r13 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x402694 h r1 r2 r8 r10 r13 r17 r18)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x144908 h r2 r3 r9 r10 r12 r13 r17)
  exact f1x295552 h b7 b9 b15 b18
theorem t713 (r0:R 0 1) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t714 h r0 r2 r8 r12 r13 r17 b7 b11 b15 b16
  · exact t715 h r0 r2 r12 r13 r17 b7 b8 b11 b15 b16
theorem t712 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have r20:R 5 6:=(h.co 5 6 (by decide)).resolve_right (fun b20 => f1x1671168 h b15 b16 b19 b20)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x1192073 h r0 r3 r7 r12 r13 r17 r20)
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x1192197 h r0 r2 r8 r12 r13 r17 r20)
  exact f1x819464 h b3 b8 b15 b18 b19
theorem t711 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x667793 h r0 r4 r7 r12 r13 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x668165 h r0 r2 r9 r12 r13 r17 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x98328 h b3 b4 b15 b16)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1192073 h r0 r3 r7 r12 r13 r17 r20)
  exact f1x1376784 h b4 b9 b16 b18 b20
theorem t710 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  rcases h.co 4 6 (by decide) with r19|b19
  · exact t711 h r0 r2 r7 r12 r13 r17 r19 b11 b15 b16 b18
  · exact t712 h r0 r2 r7 r12 r13 r17 b11 b15 b16 b18 b19
theorem t709 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b14:B 2 6) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x575488 h b11 b14 b15 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r6 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x667793 h r0 r4 r7 r12 r13 r17 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide)).resolve_left (fun r1 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  exact f1x67602 h b1 b4 b11 b16
theorem t708 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x413841 h r0 r4 r7 r12 r14 r17 r18)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  exact f1x98328 h b3 b4 b15 b16
theorem t707 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b15:B 3 4) (b16:B 3 5) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t708 h r0 r2 r7 r12 r13 r14 r17 r18 b11 b15 b16
  · exact t709 h r0 r2 r7 r12 r13 r17 r18 b11 b14 b15 b16
end A5.App.FQuadSeven
