import A5AppFiveStarT15
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t318 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) (b14:B 2 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x2442 h r1 r3 r7 r8 r11)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x262548 h r2 r4 r7 r8 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x524708 h r2 r5 r7 r8 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x131496 h r3 r5 r7 r8 r17)
  exact f1x661504 h b11 b12 b17 b19
theorem t317 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t318 h r1 r2 r3 r5 r7 r8 r18 b0 b6 b9 b12 b14
  · exact t319 h r1 r2 r3 r5 r7 r18 b0 b6 b8 b9 b12 b14
theorem t316 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r14:R 2 6) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x17542 h r1 r2 r7 r10 r14)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x573446 h r1 r2 r14 r15 r19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x542732 h r2 r3 r11 r14 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x802834 h r1 r4 r14 r18 r19)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x794658 h r1 r5 r13 r18 r19)
  exact f1x1584 h b4 b5 b9 b10
theorem t315 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (b0:B 0 1) (b6:B 1 2) (b9:B 1 5) (b12:B 2 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t316 h r1 r2 r3 r7 r14 r18 b0 b6 b9 b12
  · exact t317 h r1 r2 r3 r7 r18 b0 b6 b9 b12 b14
theorem t314 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (b0:B 0 1) (b6:B 1 2) (b12:B 2 4) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x8838 h r1 r2 r7 r9 r13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x262796 h r2 r3 r7 r9 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x2706 h r1 r4 r7 r9 r11)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x33432 h r3 r4 r7 r9 r15)
  exact f1x305152 h b11 b13 b15 b18
theorem t313 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (b0:B 0 1) (b6:B 1 2) (b12:B 2 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t314 h r1 r2 r3 r7 r9 b0 b6 b12
  · exact t315 h r1 r2 r3 r7 b0 b6 b9 b12
theorem t312 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x262417 h b0 b4 b8 b18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270656 h b6 b8 b13 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x8838 h r1 r2 r7 r9 r13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45076 h r2 r4 r12 r13 r15)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x262665 h b0 b3 b9 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x77836 h r2 r3 r12 r13 r16)
  exact f1x99072 h b8 b9 b15 b16
theorem t311 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x68160 h b6 b9 b11 b16)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x268308 h r2 r4 r11 r12 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x8273 h b0 b4 b6 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303110 h r1 r2 r13 r15 r18)
  exact f1x99072 h b8 b9 b15 b16
theorem t310 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x16481 h b0 b5 b6 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x131760 h r4 r5 r7 r9 r17)
  exact f1x221184 h b13 b14 b16 b17
theorem t309 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b3:B 0 4) (b6:B 1 2) (b8:B 1 4) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x17542 h r1 r2 r7 r10 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573446 h r1 r2 r14 r15 r19)
  exact f1x525321 h b0 b3 b10 b19
theorem t308 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b16:B 3 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x8838 h r1 r2 r7 r9 r13)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x262796 h r2 r3 r7 r9 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x268928 h r7 r9 r11 r12 r18)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x35136 h b6 b8 b11 b15)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t309 h r1 r2 r4 r7 r9 r12 r14 r15 r18 b0 b3 b6 b8 b11 b13 b16
  · exact t310 h r1 r2 r4 r7 r9 r12 r15 r18 b0 b3 b6 b8 b11 b13 b14 b16
theorem t307 (r1:R 0 2) (r2:R 0 3) (r7:R 1 3) (r12:R 2 4) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x331782 h r1 r2 r12 r16 r18)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t308 h r1 r2 r7 r9 r12 r18 b0 b6 b8 b16
  · exact t311 h r1 r2 r7 r12 r18 b0 b6 b8 b9 b16
end A5.App.FFiveStar
