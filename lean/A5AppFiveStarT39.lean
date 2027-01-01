import A5AppFiveStarT38
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t42 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (b6:B 1 2) (b7:B 1 3) (b13:B 2 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x73920 h b6 b7 b13 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x68099 h r0 r1 r9 r11 r16)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x98825 h r0 r3 r9 r15 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x66316 h r2 r3 r8 r9 r16)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x71704 h r3 r4 r11 r12 r16)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x270656 h b6 b8 b13 b18)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t43 h r0 r2 r3 r9 r11 r12 r14 r16 r18 b1 b4 b6 b7 b8 b13 b15
  · exact t44 h r0 r2 r3 r9 r11 r12 r16 r18 b1 b4 b6 b7 b8 b13 b14 b15
theorem t41 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x196656 h b4 b5 b16 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25121 h r0 r5 r9 r13 r14)
  exact f1x147648 h b6 b7 b14 b17
theorem t40 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x134147 h r0 r1 r10 r11 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657418 h r1 r3 r11 r17 r19)
  exact f1x529472 h b6 b10 b12 b19
theorem t39 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (b6:B 1 2) (b7:B 1 3) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x10757 h r0 r2 r9 r11 r13)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12809 h r0 r3 r9 r12 r13)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x68099 h r0 r1 r9 r11 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x8970 h r1 r3 r8 r9 r13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x43032 h r3 r4 r11 r13 r15)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t40 h r0 r1 r3 r9 r11 r13 r15 r17 r18 b2 b4 b6 b7 b8 b12 b16
  · exact t41 h r0 r1 r3 r9 r11 r13 r15 r18 b2 b4 b6 b7 b8 b12 b16 b17
theorem t38 (r0:R 0 1) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t39 h r0 r3 r9 r11 r13 b6 b7
  · exact t42 h r0 r3 r9 r11 b6 b7 b13
theorem t37 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b6:B 1 2) (b7:B 1 3) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t38 h r0 r3 r9 r11 b6 b7
  · exact t45 h r0 r3 r11 b6 b7 b9
theorem t36 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (b1:B 0 2) (b6:B 1 2) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x266258 h b1 b4 b12 b18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x10385 h r0 r4 r7 r11 r13)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x33432 h r3 r4 r7 r9 r15)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x36870 h b1 b2 b12 b15)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x270656 h b6 b8 b13 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x66316 h r2 r3 r8 r9 r16)
  exact f1x110592 h b12 b13 b15 b16
theorem t35 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x196656 h b4 b5 b16 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147587 h r0 r1 r7 r14 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x134147 h r0 r1 r10 r11 r17)
  exact f1x21760 h b8 b10 b12 b14
theorem t34 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (b2:B 0 3) (b4:B 0 5) (b6:B 1 2) (b8:B 1 4) (b12:B 2 4) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18593 h r0 r5 r7 r11 r14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x3234 h r1 r5 r7 r10 r11)
  exact f1x21760 h b8 b10 b12 b14
theorem t33 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (b6:B 1 2) (b12:B 2 4) (b18:B 4 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x2442 h r1 r3 r7 r8 r11)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x68099 h r0 r1 r9 r11 r16)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x2706 h r1 r4 r7 r9 r11)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x270656 h b6 b8 b13 b18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x10757 h r0 r2 r9 r11 r13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t34 h r0 r1 r3 r5 r7 r9 r11 r13 r15 b2 b4 b6 b8 b12 b16 b18
  · exact t35 h r0 r1 r3 r7 r9 r11 r13 r15 b2 b4 b5 b6 b8 b12 b16 b18
theorem t32 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (b6:B 1 2) (b12:B 2 4) (b18:B 4 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x266816 h b6 b9 b12 b18)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t33 h r0 r1 r3 r7 r9 r11 b6 b12 b18
  · exact t36 h r0 r3 r7 r9 r11 b1 b6 b12 b18
theorem t31 (r0:R 0 1) (r3:R 0 4) (r7:R 1 3) (r11:R 2 3) (r15:R 3 4) (r18:R 4 5) (b4:B 0 5) (b6:B 1 2) (b10:B 1 6) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x557217 h r0 r5 r7 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x655497 h r0 r3 r7 r17 r19)
  exact f1x196656 h b4 b5 b16 b17
end A5.App.FFiveStar
