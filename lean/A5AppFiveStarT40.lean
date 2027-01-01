import A5AppFiveStarT39
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t30 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164873 h r0 r3 r10 r15 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x33960 h r3 r5 r7 r10 r15)
  exact f1x196656 h b4 b5 b16 b17
theorem t29 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x110592 h b12 b13 b15 b16)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x295057 h r0 r4 r7 r15 r18)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t30 h r0 r3 r7 r10 r11 r15 r18 b4 b6 b12 b13 b16
  · exact t31 h r0 r3 r7 r11 r15 r18 b4 b6 b10 b12 b13 b16
theorem t28 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x655497 h r0 r3 r7 r17 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147587 h r0 r1 r7 r14 r17)
  exact f1x540992 h b6 b8 b14 b19
theorem t27 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18593 h r0 r5 r7 r11 r14)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540992 h b6 b8 b14 b19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x557217 h r0 r5 r7 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x655497 h r0 r3 r7 r17 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t26 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r13:R 2 5) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x10385 h r0 r4 r7 r11 r13)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x272396 h r2 r3 r11 r13 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x272768 h r7 r8 r11 r13 r18)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t27 h r0 r3 r5 r7 r11 r13 r18 b2 b4 b6 b8 b12 b16
  · exact t28 h r0 r3 r7 r11 r13 r18 b2 b4 b5 b6 b8 b12 b16
theorem t25 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r18:R 4 5) (b6:B 1 2) (b12:B 2 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x327817 h r0 r3 r7 r16 r18)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t26 h r0 r3 r7 r11 r13 r18 b6 b12 b16
  · exact t29 h r0 r3 r7 r11 r18 b6 b12 b13 b16
theorem t24 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (b6:B 1 2) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x6281 h r0 r3 r7 r11 r12)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t25 h r0 r3 r7 r11 r18 b6 b12
  · exact t32 h r0 r3 r7 r11 b6 b12 b18
theorem t23 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b6:B 1 2) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t24 h r0 r3 r7 r11 b6
  · exact t37 h r0 r3 r11 b6 b7
theorem t22 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x557092 h b2 b5 b15 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x133217 h r0 r5 r6 r11 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t21 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r19:R 4 6) (b2:B 0 3) (b12:B 2 4) (b14:B 2 6) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x525386 h r1 r3 r6 r10 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x657418 h r1 r3 r11 r17 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t20 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r12:R 2 4) (r19:R 4 6) (b2:B 0 3) (b14:B 2 6) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x6281 h r0 r3 r7 r11 r12)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x4696 h r3 r4 r6 r9 r12)
  exact f1x295552 h b7 b9 b15 b18
theorem t19 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r11:R 2 3) (r19:R 4 6) (b2:B 0 3) (b15:B 3 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x540745 h r0 r3 r6 r14 r19)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t20 h r0 r3 r4 r6 r11 r12 r19 b2 b14 b15 b16 b18
  · exact t21 h r0 r3 r4 r6 r11 r19 b2 b12 b14 b15 b16 b18
end A5.App.FFiveStar
