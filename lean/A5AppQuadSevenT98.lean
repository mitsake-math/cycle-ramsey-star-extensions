import A5AppQuadSevenT97
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t862 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t863 h r0 r1 r2 r8 r13 r17 r18 b3 b11 b12 b15
  · exact t864 h r0 r1 r2 r8 r13 r17 b3 b11 b12 b15 b18
theorem t861 (r0:R 0 1) (r13:R 2 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t862 h r0 r1 r2 r8 r13 r17 b3 b11 b12 b15
  · exact t865 h r0 r1 r2 r13 r17 b3 b8 b11 b12 b15
theorem t860 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide)).resolve_right (fun b19 => f1x575488 h b11 b14 b15 b19)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x22594 h b1 b6 b11 b12 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r16 => f0x729347 h r0 r1 r8 r13 r16 r17 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t859 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r8:R 1 4) (r13:R 2 5) (r14:R 2 6) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r18 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x156056 h r3 r4 r7 r8 r13 r14 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have b20:B 5 6:=(h.co 5 6 (by decide)).resolve_left (fun r20 => f0x1188234 h r1 r3 r7 r8 r13 r17 r20)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x294932 h b2 b4 b15 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x156428 h r2 r3 r8 r9 r13 r14 r17)
  exact f1x266816 h b6 b9 b12 b18
theorem t858 (r0:R 0 1) (r3:R 0 4) (r13:R 2 5) (r17:R 3 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x35136 h b6 b8 b11 b15)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x37056 h b6 b7 b12 b15)
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t859 h r0 r3 r7 r8 r13 r14 r17 b6 b11 b12 b15
  · exact t860 h r0 r3 r7 r8 r13 r17 b6 b11 b12 b14 b15
theorem t857 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x333824 h b11 b12 b16 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x823552 h b8 b12 b15 b18 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide)).resolve_left (fun r5 => f0x205160 h r3 r5 r6 r8 r13 r16 r17)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x213336 h r3 r4 r6 r8 r14 r16 r17)
  exact f1x786480 h b4 b5 b18 b19
theorem t856 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b8 => f1x6528 h b7 b8 b11 b12)
  have r16:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b16 => f1x100484 h b2 b7 b11 b15 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x729161 h r0 r3 r6 r13 r16 r17 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x475209 h r0 r3 r6 r14 r16 r17 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t855 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925827 h r0 r1 r7 r13 r17 r18 r19)
  exact f1x575488 h b11 b14 b15 b19
theorem t854 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t855 h r0 r1 r3 r6 r7 r13 r17 r18 b2 b11 b12 b15
  · exact t856 h r0 r1 r3 r6 r13 r17 r18 b2 b7 b11 b12 b15
theorem t853 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide)).resolve_left (fun r19 => f0x925765 h r0 r2 r6 r13 r17 r18 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x402508 h r2 r3 r6 r10 r13 r17 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide)).resolve_right (fun b7 => f1x558208 h b7 b10 b15 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide)).resolve_left (fun r14 => f0x417929 h r0 r3 r7 r13 r14 r17 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t852 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t853 h r0 r2 r3 r6 r13 r17 r18 b11 b12 b15
  · exact t854 h r0 r3 r6 r13 r17 r18 b2 b11 b12 b15
theorem t851 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 4 5 (by decide) with r18|b18
  · exact t852 h r0 r3 r6 r13 r17 r18 b11 b12 b15
  · exact t857 h r0 r3 r6 r13 r17 b11 b12 b15 b18
end A5.App.FQuadSeven
