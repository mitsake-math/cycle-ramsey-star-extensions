import A5AppQuadStarT21
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t926 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x11020 h r2 r3 r8 r9 r11 r13)
  exact f1x328064 h b7 b8 b16 b18
theorem t925 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x41610 h r1 r3 r7 r9 r13 r15)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12940 h r2 r3 r7 r9 r12 r13)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x655562 h r1 r3 r6 r7 r17 r19)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x21760 h b8 b10 b12 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x11020 h r2 r3 r8 r9 r11 r13)
  exact f1x333824 h b11 b12 b16 b18
theorem t924 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x721417 h r0 r3 r9 r16 r17 r19)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t925 h r0 r1 r2 r3 r7 r9 r13 r17 r19 b4 b5 b10 b14 b16 b18
  · exact t926 h r0 r1 r2 r3 r9 r13 r17 r19 b4 b5 b7 b10 b14 b16 b18
theorem t923 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x272645 h r0 r2 r8 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x43529 h r0 r3 r9 r11 r13 r15)
  exact f1x558208 h b7 b10 b15 b19
theorem t922 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) (b19:B 4 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303235 h r0 r1 r7 r13 r15 r18)
  exact f1x575488 h b11 b14 b15 b19
theorem t921 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x918021 h r0 r2 r9 r17 r18 r19)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t922 h r0 r1 r2 r3 r7 r9 r13 r17 r18 b4 b5 b10 b14 b19
  · exact t923 h r0 r1 r2 r3 r9 r13 r17 r18 b4 b5 b7 b10 b14 b19
theorem t920 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r13:R 2 5) (r17:R 3 6) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x140806 h r1 r2 r9 r10 r13 r17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t921 h r0 r1 r2 r3 r9 r13 r17 r18 b4 b5 b10 b14
  · exact t924 h r0 r1 r2 r3 r9 r13 r17 b4 b5 b10 b14 b18
theorem t919 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t920 h r0 r1 r2 r3 r9 r13 r17 b4 b5 b14
  · exact t927 h r0 r1 r2 r3 r9 r13 b4 b5 b14 b17
theorem t918 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264842 h r1 r3 r7 r9 r11 r18)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x266886 h r1 r2 r7 r9 r12 r18)
  exact f1x529472 h b6 b10 b12 b19
theorem t917 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r18:R 4 5) (b4:B 0 5) (b5:B 0 6) (b10:B 1 6) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x295494 h r1 r2 r6 r9 r15 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x264780 h r2 r3 r6 r9 r11 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x147788 h r2 r3 r6 r8 r14 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x558208 h b7 b10 b15 b19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x266886 h r1 r2 r7 r9 r12 r18)
  exact f1x110592 h b12 b13 b15 b16
theorem t916 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (b4:B 0 5) (b5:B 0 6) (b13:B 2 5) (b16:B 3 5) (b19:B 4 6) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x786480 h b4 b5 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x280074 h r1 r3 r9 r10 r14 r18)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t917 h r0 r1 r2 r3 r6 r9 r14 r17 r18 b4 b5 b10 b13 b16 b19
  · exact t918 h r0 r1 r2 r3 r9 r14 r17 r18 b4 b5 b6 b10 b13 b16 b19
theorem t915 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r14:R 2 6) (r17:R 3 6) (r19:R 4 6) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x573571 h r0 r1 r7 r14 r15 r19)
  exact f1x305152 h b11 b13 b15 b18
end A5.App.FQuadStar
