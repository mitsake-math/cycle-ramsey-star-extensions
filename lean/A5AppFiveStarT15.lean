import A5AppFiveStarT14
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t330 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x65746 h r1 r4 r6 r7 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x262482 h r1 r4 r6 r8 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x2706 h r1 r4 r7 r9 r11)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x4882 h r1 r4 r8 r9 r12)
  exact f1x333824 h b11 b12 b16 b18
theorem t329 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) (b15:B 3 4) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x33029 h b0 b2 b8 b15)
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t330 h r1 r4 r6 r7 r8 b0 b2 b15
  · exact t331 h r1 r6 r7 r8 b0 b2 b4 b15
theorem t328 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x262665 h b0 b3 b9 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x327692 h b2 b3 b16 b18)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x65746 h r1 r4 r6 r7 r16)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x102976 h r6 r9 r12 r15 r16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x262417 h b0 b4 b8 b18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x106816 h r6 r8 r13 r15 r16)
  exact f1x12312 h b3 b4 b12 b13
theorem t327 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x10260 h b2 b4 b11 b13)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x297536 h r6 r9 r11 r15 r18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x66053 h b0 b2 b9 b16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x330048 h r6 r8 r11 r16 r18)
  exact f1x792 h b3 b4 b8 b9
theorem t326 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b8:B 1 4) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x132101 h b0 b2 b10 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x17938 h r1 r4 r9 r10 r14)
  exact f1x221184 h b13 b14 b16 b17
theorem t325 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b8:B 1 4) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x131298 h r1 r5 r6 r7 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x169024 h r6 r10 r12 r15 r17)
  exact f1x1320 h b3 b5 b8 b10
theorem t324 (r1:R 0 2) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b13:B 2 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x65746 h r1 r4 r6 r7 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x262482 h r1 r4 r6 r8 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x296978 h r1 r4 r11 r15 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x6156 h b2 b3 b11 b12)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t325 h r1 r4 r6 r7 r9 r12 r15 r17 r18 b0 b2 b3 b8 b11 b13 b16
  · exact t326 h r1 r4 r6 r7 r9 r12 r15 r18 b0 b2 b3 b8 b11 b13 b16 b17
theorem t323 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (r18:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x303296 h r6 r7 r13 r15 r18)
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t324 h r1 r4 r6 r7 r15 r18 b0 b2 b3 b13
  · exact t327 h r1 r6 r7 r15 r18 b0 b2 b3 b4 b13
theorem t322 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (r15:R 3 4) (b0:B 0 1) (b2:B 0 3) : False:=by
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x32970 h r1 r3 r6 r7 r15)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t323 h r1 r6 r7 r15 r18 b0 b2 b3
  · exact t328 h r1 r6 r7 r15 b0 b2 b3 b18
theorem t321 (r1:R 0 2) (r6:R 1 2) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t322 h r1 r6 r7 r15 b0 b2
  · exact t329 h r1 r6 r7 b0 b2 b15
theorem t320 (r1:R 0 2) (r7:R 1 3) (b0:B 0 1) (b2:B 0 3) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t321 h r1 r6 r7 b0 b2
  · exact t336 h r1 r7 b0 b2 b6
theorem t319 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r18:R 4 5) (b0:B 0 1) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x13056 h b8 b9 b12 b13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x303110 h r1 r2 r13 r15 r18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x272396 h r2 r3 r11 r13 r18)
  exact f1x35136 h b6 b8 b11 b15
end A5.App.FFiveStar
