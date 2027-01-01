import A5AppFiveStarT35
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t78 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x36870 h b1 b2 b12 b15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x10757 h r0 r2 r9 r11 r13)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x163880 h b3 b5 b15 b17)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x37056 h b6 b7 b12 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x67665 h r0 r4 r6 r11 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x3172 h r2 r5 r6 r10 r11)
  exact f1x198144 h b9 b10 b16 b17
theorem t77 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b12:B 2 4) (b17:B 3 6) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x98577 h r0 r4 r8 r15 r16)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x43776 h r8 r9 r11 r13 r15)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x198144 h b9 b10 b16 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x25617 h r0 r4 r10 r13 r14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x558085 h r0 r2 r10 r15 r19)
  exact f1x147462 h b1 b2 b14 b17
theorem t76 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b12:B 2 4) (b17:B 3 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t77 h r0 r4 r8 r11 r13 r15 r19 b1 b3 b7 b12 b17
  · exact t78 h r0 r4 r8 r11 r13 r19 b1 b3 b7 b12 b15 b17
theorem t75 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) (b7:B 1 3) (b12:B 2 4) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x655621 h r0 r2 r8 r17 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x141360 h r4 r5 r11 r13 r17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x657728 h r6 r8 r11 r17 r19)
  exact f1x198 h b1 b2 b6 b7
theorem t74 (r0:R 0 1) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x10385 h r0 r4 r7 r11 r13)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x12561 h r0 r4 r8 r12 r13)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t75 h r0 r4 r8 r11 r13 r17 r19 b1 b3 b7 b12
  · exact t76 h r0 r4 r8 r11 r13 r19 b1 b3 b7 b12 b17
theorem t73 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (r19:R 4 6) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t74 h r0 r4 r8 r11 r13 r19 b1 b3
  · exact t79 h r0 r8 r11 r13 r19 b1 b3 b4
theorem t72 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (r13:R 2 5) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t73 h r0 r8 r11 r13 r19 b1 b3
  · exact t84 h r0 r8 r11 r13 b1 b3 b19
theorem t71 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (b1:B 0 2) (b3:B 0 4) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t72 h r0 r8 r11 r13 b1 b3
  · exact t91 h r0 r8 r11 b1 b3 b13
theorem t70 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (b3:B 0 4) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x110592 h b12 b13 b15 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x10385 h r0 r4 r7 r11 r13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270595 h r0 r1 r8 r13 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x10757 h r0 r2 r9 r11 r13)
  exact f1x295552 h b7 b9 b15 b18
theorem t69 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x18593 h r0 r5 r7 r11 r14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x147587 h r0 r1 r7 r14 r17)
  exact f1x163880 h b3 b5 b15 b17
theorem t68 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r12:R 2 4) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134147 h r0 r1 r10 r11 r17)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x3234 h r1 r5 r7 r10 r11)
  exact f1x163880 h b3 b5 b15 b17
theorem t67 (r0:R 0 1) (r1:R 0 2) (r4:R 0 5) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (b3:B 0 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x6405 h r0 r2 r8 r11 r12)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x12561 h r0 r4 r8 r12 r13)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x4882 h r1 r4 r8 r9 r12)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x327692 h b2 b3 b16 b18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x266321 h r0 r4 r6 r12 r18)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x73920 h b6 b7 b13 b16)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t68 h r0 r1 r4 r7 r8 r10 r11 r12 r18 b2 b3 b6 b9 b13 b15 b16
  · exact t69 h r0 r1 r4 r7 r8 r11 r12 r18 b2 b3 b6 b9 b10 b13 b15 b16
end A5.App.FFiveStar
