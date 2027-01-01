import A5AppQuadSevenT96
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t874 (r0:R 0 1) (r14:R 2 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 3 4 (by decide) with r15|b15
  · exact t875 h r0 r14 r15 b11 b12 b13
  · exact t898 h r0 r14 b11 b12 b13 b15
theorem t873 (r0:R 0 1) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t874 h r0 r14 b11 b12 b13
  · exact t905 h r0 b11 b12 b13 b14
theorem t872 (r0:R 0 1) (r2:R 0 3) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x549516 h r2 r3 r7 r9 r13 r14 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x287884 h r2 r3 r7 r10 r13 r14 r18)
  exact f1x198144 h b9 b10 b16 b17
theorem t871 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x795782 h r1 r2 r7 r10 r13 r18 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x803462 h r1 r2 r7 r9 r14 r18 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t870 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x231552 h b7 b11 b15 b16 b17)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x231428 h b2 b11 b15 b16 b17)
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t871 h r0 r1 r2 r7 r13 r14 r18 r19 b11 b12 b15 b16 b17
  · exact t872 h r0 r2 r7 r13 r14 r18 r19 b1 b11 b12 b15 b16 b17
theorem t869 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x614537 h r0 r3 r7 r13 r14 r16 r19)
  exact f1x166020 h b2 b7 b11 b15 b17
theorem t868 (r0:R 0 1) (r2:R 0 3) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide)).resolve_left (fun r8 => f0x614661 h r0 r2 r8 r13 r14 r16 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x868421 h r0 r2 r6 r14 r16 r18 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x614537 h r0 r3 r7 r13 r14 r16 r19)
  exact f1x299272 h b3 b8 b12 b15 b18
theorem t867 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t868 h r0 r2 r13 r14 r16 r19 b11 b12 b15 b17
  · exact t869 h r0 r13 r14 r16 r19 b2 b11 b12 b15 b17
theorem t866 (r0:R 0 1) (r13:R 2 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 3 5 (by decide) with r16|b16
  · exact t867 h r0 r13 r14 r16 r19 b11 b12 b15 b17
  · exact t870 h r0 r13 r14 r19 b11 b12 b15 b16 b17
theorem t865 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r13:R 2 5) (r17:R 3 6) (b3:B 0 4) (b8:B 1 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x561416 h b3 b8 b12 b15 b19)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  exact f1x299272 h b3 b8 b12 b15 b18
theorem t864 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x333824 h b11 b12 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  exact f1x823304 h b3 b12 b15 b18 b19
theorem t863 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x418053 h r0 r2 r8 r13 r14 r17 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x402694 h r1 r2 r8 r10 r13 r17 r18)
  have r5:R 0 6:=(h.co 0 6 (by decide)).resolve_right (fun b5 => f1x20520 h b3 b5 b12 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide)).resolve_left (fun r7 => f0x401826 h r1 r5 r7 r8 r13 r17 r18)
  exact f1x19584 h b7 b10 b11 b14
end A5.App.FQuadSeven
