import A5AppFiveStarT40
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t18 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (b2:B 0 3) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x294932 h b2 b4 b15 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67665 h r0 r4 r6 r11 r16)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t19 h r0 r3 r4 r6 r11 r19 b2 b15 b16 b18
  · exact t22 h r0 r3 r4 r6 r11 b2 b15 b16 b18 b19
theorem t17 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b2:B 0 3) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x73734 h b1 b2 b13 b16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x262730 h r1 r3 r6 r9 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x99072 h b8 b9 b15 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x2442 h r1 r3 r7 r8 r11)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x262482 h r1 r4 r6 r8 r18)
  exact f1x660 h b2 b4 b7 b9
theorem t16 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1188 h b2 b5 b7 b10)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x21513 h r0 r3 r10 r12 r14)
  exact f1x24624 h b4 b5 b13 b14
theorem t15 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b2:B 0 3) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133217 h r0 r5 r6 r11 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x528481 h r0 r5 r6 r12 r19)
  exact f1x655744 h b7 b8 b17 b19
theorem t14 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b2:B 0 3) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x67665 h r0 r4 r6 r11 r16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x327817 h r0 r3 r7 r16 r18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x329738 h r1 r3 r11 r16 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x330048 h r6 r8 r11 r16 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x36870 h b1 b2 b12 b15)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t15 h r0 r3 r5 r6 r9 r11 r12 r16 r18 b1 b2 b4 b7 b8 b13 b15
  · exact t16 h r0 r3 r6 r9 r11 r12 r16 r18 b1 b2 b4 b5 b7 b8 b13 b15
theorem t13 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r18:R 4 5) (b2:B 0 3) (b15:B 3 4) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x270409 h r0 r3 r6 r13 r18)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t14 h r0 r3 r6 r11 r16 r18 b2 b13 b15
  · exact t17 h r0 r3 r6 r11 r18 b2 b13 b15 b16
theorem t12 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (b2:B 0 3) (b15:B 3 4) : False:=by
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t13 h r0 r3 r6 r11 r18 b2 b15
  · exact t18 h r0 r3 r6 r11 b2 b15 b18
theorem t11 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x19461 h r0 r2 r10 r11 r14)
  exact f1x24624 h b4 b5 b13 b14
theorem t10 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r5:R 0 6) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b7:B 1 3) (b8:B 1 4) (b9:B 1 5) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133217 h r0 r5 r6 r11 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x3172 h r2 r5 r6 r10 r11)
  exact f1x165120 h b8 b10 b15 b17
theorem t9 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (b8:B 1 4) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x99072 h b8 b9 b15 b16)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x67665 h r0 r4 r6 r11 r16)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x73797 h r0 r2 r6 r13 r16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x13056 h b8 b9 b12 b13)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x6281 h r0 r3 r7 r11 r12)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x329738 h r1 r3 r11 r16 r18)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t10 h r0 r2 r3 r5 r6 r11 r12 r16 r18 b1 b4 b7 b8 b9 b13 b15
  · exact t11 h r0 r2 r3 r6 r11 r12 r16 r18 b1 b4 b5 b7 b8 b9 b13 b15
theorem t8 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (b4:B 0 5) (b8:B 1 4) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x24624 h b4 b5 b13 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133217 h r0 r5 r6 r11 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x3172 h r2 r5 r6 r10 r11)
  exact f1x165120 h b8 b10 b15 b17
theorem t7 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (b4:B 0 5) (b8:B 1 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x147525 h r0 r2 r6 r14 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x19461 h r0 r2 r10 r11 r14)
  exact f1x165120 h b8 b10 b15 b17
end A5.App.FFiveStar
