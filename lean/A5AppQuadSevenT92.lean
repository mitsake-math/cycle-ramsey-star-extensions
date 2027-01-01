import A5AppQuadSevenT91
namespace A5.App.FQuadSeven
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t934 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) : False:=by
  rcases h.co 2 6 (by decide) with r14|b14
  · exact t935 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r14 r20 b0
  · exact t936 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r20 b0 b14
theorem t933 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (r20:R 5 6) (b0:B 0 1) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t934 h r1 r2 r3 r4 r5 r6 r7 r8 r9 r20 b0
  · exact t947 h r1 r2 r3 r5 r6 r7 r8 r9 r20 b0 b4
theorem t932 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r9:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 5 6 (by decide) with r20|b20
  · exact t933 h r1 r2 r3 r5 r6 r7 r8 r9 r20 b0
  · exact t956 h r1 r2 r3 r5 r6 r7 r8 r9 b0 b20
theorem t931 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 1 4 (by decide) with r8|b8
  · exact t932 h r1 r2 r3 r5 r6 r7 r8 r9 b0
  · exact t1009 h r1 r2 r3 r5 r6 r7 r9 b0 b8
theorem t930 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t931 h r1 r2 r3 r5 r6 r7 r9 b0
  · exact t1048 h r1 r3 r5 r6 r7 r9 b0 b2
theorem t929 (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 1 2 (by decide) with r6|b6
  · exact t930 h r1 r3 r5 r6 r7 r9 b0
  · exact t1089 h r1 r3 r5 r7 r9 b0 b6
theorem t928 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) : False:=by
  rcases h.co 0 6 (by decide) with r5|b5
  · exact t929 h r1 r3 r5 r7 r9 b0
  · exact t1152 h r1 r3 r7 r9 b0 b5
theorem t927 (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (b0:B 0 1) : False:=by
  rcases h.co 1 5 (by decide) with r9|b9
  · exact t928 h r1 r3 r7 r9 b0
  · exact t1231 h r1 r3 r7 b0 b9
theorem t926 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t927 h r1 r3 r7 b0
  · exact t1338 h r1 r7 b0 b3
theorem t925 (r1:R 0 2) (b0:B 0 1) : False:=by
  rcases h.co 1 3 (by decide) with r7|b7
  · exact t926 h r1 r7 b0
  · exact t1487 h r1 b0 b7
theorem t924 (b0:B 0 1) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t925 h r1 b0
  · exact t1688 h b0 b1
theorem t923 (r0:R 0 1) (r1:R 0 2) (r6:R 1 2) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b9:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r9 => f0x721482 h r1 r3 r6 r9 r16 r17 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide)).resolve_left (fun r10 => f0x459850 h r1 r3 r6 r10 r16 r17 r18)
  exact f1x26112 h b9 b10 b13 b14
end A5.App.FQuadSeven
