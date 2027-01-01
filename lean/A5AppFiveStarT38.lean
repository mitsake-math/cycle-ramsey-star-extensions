import A5AppFiveStarT37
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t54 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (b2:B 0 3) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x134147 h r0 r1 r10 r11 r17)
  exact f1x1188 h b2 b5 b7 b10
theorem t53 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x6405 h r0 r2 r8 r11 r12)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540992 h b6 b8 b14 b19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x657418 h r1 r3 r11 r17 r19)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x594 h b1 b4 b6 b9)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268308 h r2 r4 r11 r12 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x71704 h r3 r4 r11 r12 r16)
  exact f1x328064 h b7 b8 b16 b18
theorem t52 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x137256 h r3 r5 r11 r12 r17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t53 h r0 r2 r3 r11 r12 r17 b5 b6 b7 b9 b14
  · exact t54 h r0 r3 r11 r12 r17 b2 b5 b6 b7 b9 b14
theorem t51 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x147648 h b6 b7 b14 b17)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t52 h r0 r3 r11 r12 r17 b6 b7 b9 b14
  · exact t55 h r0 r3 r11 r17 b6 b7 b9 b12 b14
theorem t50 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b15:B 3 4) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x37056 h b6 b7 b12 b15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x21513 h r0 r3 r10 r12 r14)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x295552 h b7 b9 b15 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x558208 h b7 b10 b15 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x542732 h r2 r3 r11 r14 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x870400 h r11 r14 r16 r18 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x198 h b1 b2 b6 b7)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x540931 h r0 r1 r8 r14 r19)
  exact f1x99072 h b8 b9 b15 b16
theorem t49 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b1:B 0 2) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x198 h b1 b2 b6 b7)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x19461 h r0 r2 r10 r11 r14)
  exact f1x1122 h b1 b5 b6 b10
theorem t48 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x35075 h r0 r1 r8 r11 r15)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x180234 h r1 r3 r14 r15 r17)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x655744 h b7 b8 b17 b19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x573446 h r1 r2 r14 r15 r19)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x296978 h r1 r4 r11 r15 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x43032 h r3 r4 r11 r13 r15)
  exact f1x270656 h b6 b8 b13 b18
theorem t47 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x51240 h r3 r5 r11 r14 r15)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t48 h r0 r1 r3 r11 r14 r15 b5 b6 b7 b9
  · exact t49 h r0 r3 r11 r14 r15 b1 b5 b6 b7 b9
theorem t46 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (r14:R 2 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t47 h r0 r3 r11 r14 r15 b6 b7 b9
  · exact t50 h r0 r3 r11 r14 b6 b7 b9 b15
theorem t45 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t46 h r0 r3 r11 r14 b6 b7 b9
  · exact t51 h r0 r3 r11 b6 b7 b9 b14
theorem t44 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) (b14:B 2 6) (b15:B 3 4) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x24624 h b4 b5 b13 b14)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197153 h r0 r5 r9 r16 r17)
  exact f1x147648 h b6 b7 b14 b17
theorem t43 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (b1:B 0 2) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b8:B 1 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x19461 h r0 r2 r10 r11 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542732 h r2 r3 r11 r14 r19)
  exact f1x558208 h b7 b10 b15 b19
end A5.App.FFiveStar
