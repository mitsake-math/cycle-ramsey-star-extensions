import A5AppQuadStarT18
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t962 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b19:B 4 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x106755 h r0 r1 r8 r13 r15 r16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272645 h r0 r2 r8 r11 r13 r18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x41734 h r1 r2 r8 r9 r13 r15)
  exact f1x68160 h b6 b9 b11 b16
theorem t961 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x303235 h r0 r1 r7 r13 r15 r18)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t962 h r0 r1 r2 r8 r10 r13 r15 r18 b3 b4 b5 b6 b7 b19
  · exact t963 h r0 r1 r2 r10 r13 r15 r18 b3 b4 b5 b6 b7 b8 b19
theorem t960 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r13:R 2 5) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x795651 h r0 r1 r10 r13 r18 r19)
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t961 h r0 r1 r2 r10 r13 r15 r18 b3 b4 b5 b19
  · exact t964 h r0 r1 r2 r10 r13 r18 b3 b4 b5 b15 b19
theorem t959 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r10:R 1 6) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t960 h r0 r1 r2 r10 r13 r18 b3 b4 b5
  · exact t965 h r0 r1 r2 r10 r18 b3 b4 b5 b13
theorem t958 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r18:R 4 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t959 h r0 r1 r2 r10 r18 b3 b4 b5
  · exact t966 h r0 r1 r2 r18 b3 b4 b5 b10
theorem t957 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t958 h r0 r1 r2 r18 b3 b4 b5
  · exact t971 h r0 r1 r2 b3 b4 b5 b18
theorem t956 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x329801 h r0 r3 r6 r11 r16 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x329987 h r0 r1 r8 r11 r16 r18)
  exact f1x655744 h b7 b8 b17 b19
theorem t955 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x331907 h r0 r1 r7 r12 r16 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x327882 h r1 r3 r6 r7 r16 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x50314 h r1 r3 r7 r10 r14 r15)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x13056 h b8 b9 b12 b13)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x329987 h r0 r1 r8 r11 r16 r18)
  exact f1x661504 h b11 b12 b17 b19
theorem t954 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b19:B 4 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x786480 h b4 b5 b18 b19)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t955 h r0 r1 r2 r3 r7 r10 r14 r16 r18 b4 b5 b9 b13 b17 b19
  · exact t956 h r0 r1 r2 r3 r10 r14 r16 r18 b4 b5 b7 b9 b13 b17 b19
theorem t953 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10880 h b7 b9 b11 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x542981 h r0 r2 r8 r11 r14 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x52233 h r0 r3 r10 r11 r14 r15)
  exact f1x295552 h b7 b9 b15 b18
theorem t952 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x573571 h r0 r1 r7 r14 r15 r19)
  exact f1x305152 h b11 b13 b15 b18
theorem t951 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r10:R 1 6) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x852997 h r0 r2 r10 r16 r18 r19)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t952 h r0 r1 r2 r3 r7 r10 r14 r16 r19 b4 b5 b9 b13 b17 b18
  · exact t953 h r0 r1 r2 r3 r10 r14 r16 r19 b4 b5 b7 b9 b13 b17 b18
end A5.App.FQuadStar
