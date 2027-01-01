import A5AppQuadStarT58
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t482 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x17411 h b0 b1 b10 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x264594 h r1 r4 r7 r8 r11 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x70034 h r1 r4 r7 r8 r12 r16)
  exact f1x327692 h b2 b3 b16 b18
theorem t481 (r0:R 0 1) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268433 h r0 r4 r7 r11 r12 r18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x71953 h r0 r4 r8 r11 r12 r16)
  exact f1x327692 h b2 b3 b16 b18
theorem t480 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (r19:R 4 6) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x1320 h b3 b5 b8 b10)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t481 h r0 r4 r6 r7 r8 r11 r12 r17 r19 b2 b3 b5 b10 b14
  · exact t482 h r4 r6 r7 r8 r11 r12 r17 r19 b0 b2 b3 b5 b10 b14
theorem t479 (r3:R 0 4) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r11:R 2 3) (r17:R 3 6) (r19:R 4 6) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x655562 h r1 r3 r6 r7 r17 r19)
  exact f1x17411 h b0 b1 b10 b14
theorem t478 (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (r19:R 4 6) (b2:B 0 3) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x1188 h b2 b5 b7 b10)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t479 h r3 r4 r6 r7 r11 r17 r19 b2 b5 b10 b14
  · exact t480 h r4 r6 r7 r11 r17 r19 b2 b3 b5 b10 b14
theorem t477 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x1320 h b3 b5 b8 b10)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x21760 h b8 b10 b12 b14)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x659525 h r0 r2 r6 r12 r17 r19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x667668 h r2 r4 r12 r13 r17 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x17411 h b0 b1 b10 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x655562 h r1 r3 r6 r7 r17 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x725010 h r1 r4 r12 r16 r17 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x919570 h r1 r4 r11 r17 r18 r19)
  exact f1x328064 h b7 b8 b16 b18
theorem t476 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r8:R 1 4) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x655686 h r1 r2 r6 r8 r17 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x656148 h r2 r4 r8 r9 r17 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x17411 h b0 b1 b10 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x659525 h r0 r2 r6 r12 r17 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x721169 h r0 r4 r8 r16 r17 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x20520 h b3 b5 b12 b14)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x657481 h r0 r3 r6 r11 r17 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x917649 h r0 r4 r7 r17 r18 r19)
  exact f1x333824 h b11 b12 b16 b18
theorem t475 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t476 h r2 r4 r6 r8 r17 r19 b5 b10 b14
  · exact t477 h r2 r4 r6 r17 r19 b5 b8 b10 b14
theorem t474 (r4:R 0 5) (r6:R 1 2) (r17:R 3 6) (r19:R 4 6) (b5:B 0 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t475 h r2 r4 r6 r17 r19 b5 b10 b14
  · exact t478 h r4 r6 r17 r19 b2 b5 b10 b14
theorem t473 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r17:R 3 6) (r19:R 4 6) (b9:B 1 5) (b10:B 1 6) (b14:B 2 6) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x26112 h b9 b10 b13 b14)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x139504 h r4 r5 r6 r7 r13 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x532848 h r4 r5 r6 r8 r13 r19)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x19584 h b7 b10 b11 b14)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x665624 h r3 r4 r11 r13 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x567344 h r4 r5 r11 r13 r15 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x32905 h b0 b3 b7 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x204897 h r0 r5 r6 r13 r16 r17)
  exact f1x99072 h b8 b9 b15 b16
theorem t472 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r9:R 1 5) (r17:R 3 6) (r19:R 4 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x133744 h r4 r5 r6 r9 r11 r17)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x529008 h r4 r5 r6 r9 r12 r19)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x19584 h b7 b10 b11 b14)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x139504 h r4 r5 r6 r7 r13 r17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x656024 h r3 r4 r7 r9 r17 r19)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x557744 h r4 r5 r7 r9 r15 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x34826 h b1 b3 b11 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x197218 h r1 r5 r6 r9 r16 r17)
  exact f1x110592 h b12 b13 b15 b16
theorem t471 (r4:R 0 5) (r5:R 0 6) (r6:R 1 2) (r17:R 3 6) (r19:R 4 6) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t472 h r4 r5 r6 r9 r17 r19 b10 b14
  · exact t473 h r4 r5 r6 r17 r19 b9 b10 b14
end A5.App.FQuadStar
