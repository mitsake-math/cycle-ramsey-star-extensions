import A5AppFiveStarT36
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t66 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (b3:B 0 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t67 h r0 r1 r4 r8 r11 r12 b3 b15 b16
  · exact t70 h r0 r1 r4 r8 r11 b3 b12 b15 b16
theorem t65 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (b3:B 0 4) (b5:B 0 6) (b9:B 1 5) (b13:B 2 5) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x163880 h b3 b5 b15 b17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147587 h r0 r1 r7 r14 r17)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x134147 h r0 r1 r10 r11 r17)
  exact f1x26112 h b9 b10 b13 b14
theorem t64 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (b3:B 0 4) (b9:B 1 5) (b13:B 2 5) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x18593 h r0 r5 r7 r11 r14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x3234 h r1 r5 r7 r10 r11)
  exact f1x26112 h b9 b10 b13 b14
theorem t63 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (b3:B 0 4) (b9:B 1 5) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x295552 h b7 b9 b15 b18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x73859 h r0 r1 r7 r13 r16)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t64 h r0 r1 r5 r7 r8 r11 r16 b3 b9 b13 b15 b18
  · exact t65 h r0 r1 r7 r8 r11 r16 b3 b5 b9 b13 b15 b18
theorem t62 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b10:B 1 6) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x26112 h b9 b10 b13 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x540931 h r0 r1 r8 r14 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x557092 h b2 b5 b15 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x18593 h r0 r5 r7 r11 r14)
  exact f1x558208 h b7 b10 b15 b19
theorem t61 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r10:R 1 6) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b2:B 0 3) (b3:B 0 4) (b6:B 1 2) (b9:B 1 5) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x134147 h r0 r1 r10 r11 r17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x655372 h b2 b3 b17 b19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x540931 h r0 r1 r8 r14 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x529411 h r0 r1 r10 r12 r19)
  exact f1x184320 h b12 b14 b15 b17
theorem t60 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (r18:R 4 5) (b3:B 0 4) (b9:B 1 5) (b15:B 3 4) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x270595 h r0 r1 r8 r13 r18)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x327941 h r0 r2 r8 r16 r18)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x330048 h r6 r8 r11 r16 r18)
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t61 h r0 r1 r8 r10 r11 r16 r18 b2 b3 b6 b9 b13 b15
  · exact t62 h r0 r1 r8 r11 r16 r18 b2 b3 b6 b9 b10 b13 b15
theorem t59 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (r16:R 3 5) (b3:B 0 4) (b15:B 3 4) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x68099 h r0 r1 r9 r11 r16)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t60 h r0 r1 r8 r11 r16 r18 b3 b9 b15
  · exact t63 h r0 r1 r8 r11 r16 b3 b9 b15 b18
theorem t58 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r11:R 2 3) (b3:B 0 4) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x35075 h r0 r1 r8 r11 r15)
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t59 h r0 r1 r8 r11 r16 b3 b15
  · exact t66 h r0 r1 r8 r11 b3 b15 b16
theorem t57 (r0:R 0 1) (r8:R 1 4) (r11:R 2 3) (b3:B 0 4) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t58 h r0 r1 r8 r11 b3
  · exact t71 h r0 r8 r11 b1 b3
theorem t56 (r0:R 0 1) (r11:R 2 3) (b3:B 0 4) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t57 h r0 r8 r11 b3
  · exact t98 h r0 r11 b3 b8
theorem t55 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b12:B 2 4) (b14:B 2 6) : False:=by
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x37056 h b6 b7 b12 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x164873 h r0 r3 r10 r15 r17)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x266816 h b6 b9 b12 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x529472 h b6 b10 b12 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x657418 h r1 r3 r11 r17 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x927744 h r11 r13 r17 r18 r19)
  exact f1x26112 h b9 b10 b13 b14
end A5.App.FFiveStar
