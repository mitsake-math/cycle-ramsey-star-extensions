import A5AppQuadStarT14
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t1010 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102915 h r0 r1 r9 r12 r15 r16)
  exact f1x327692 h b2 b3 b16 b18
theorem t1009 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x327692 h b2 b3 b16 b18)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x803331 h r0 r1 r9 r14 r18 r19)
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x6156 h b2 b3 b11 b12)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x303235 h r0 r1 r7 r13 r15 r18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x396 h b2 b3 b7 b8)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x180483 h r0 r1 r8 r14 r15 r17)
  exact f1x655372 h b2 b3 b17 b19
theorem t1008 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (r16:R 3 5) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x102915 h r0 r1 r9 r12 r15 r16)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x213507 h r0 r1 r9 r14 r16 r17)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x6156 h b2 b3 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x12312 h b3 b4 b12 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x106755 h r0 r1 r8 r13 r15 r16)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x396 h b2 b3 b7 b8)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x573571 h r0 r1 r7 r14 r15 r19)
  exact f1x655372 h b2 b3 b17 b19
theorem t1007 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r14:R 2 6) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 5 (by decide) (by decide) with r16|b16
  · exact t1008 h r0 r1 r9 r14 r15 r16 b2 b3 b4 b5
  · exact t1009 h r0 r1 r9 r14 r15 b2 b3 b4 b5 b16
theorem t1006 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t1007 h r0 r1 r9 r14 r15 b2 b3 b4 b5
  · exact t1010 h r0 r1 r9 r15 b2 b3 b4 b5 b14
theorem t1005 (r0:R 0 1) (r1:R 0 2) (r15:R 3 4) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t1006 h r0 r1 r9 r15 b2 b3 b4 b5
  · exact t1011 h r0 r1 r15 b2 b3 b4 b5 b9
theorem t1004 (r0:R 0 1) (r1:R 0 2) (b2:B 0 3) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t1005 h r0 r1 r15 b2 b3 b4 b5
  · exact t1014 h r0 r1 b2 b3 b4 b5 b15
theorem t1003 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x534026 h r1 r3 r9 r10 r13 r19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x18468 h b2 b5 b11 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x287753 h r0 r3 r10 r13 r14 r18)
  exact f1x786480 h b4 b5 b18 b19
theorem t1002 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r9:R 1 5) (r10:R 1 6) (r11:R 2 3) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b16:B 3 5) : False:=by
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x138249 h r0 r3 r10 r11 r12 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x134410 h r1 r3 r8 r10 r11 r17)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x280074 h r1 r3 r9 r10 r14 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x795651 h r0 r1 r10 r13 r18 r19)
  exact f1x557092 h b2 b5 b15 b19
theorem t1001 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b7:B 1 3) (b16:B 3 5) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x660 h b2 b4 b7 b9)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1188 h b2 b5 b7 b10)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t1002 h r0 r1 r3 r9 r10 r11 r17 b2 b4 b5 b7 b16
  · exact t1003 h r0 r1 r3 r9 r10 r17 b2 b4 b5 b7 b11 b16
theorem t1000 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x18468 h b2 b5 b11 b14)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x24624 h b4 b5 b13 b14)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x294932 h b2 b4 b15 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x43529 h r0 r3 r9 r11 r13 r15)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x138249 h r0 r3 r10 r11 r12 r17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x560131 h r0 r1 r10 r11 r15 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t999 (r0:R 0 1) (r1:R 0 2) (r3:R 0 4) (r7:R 1 3) (r14:R 2 6) (r17:R 3 6) (b2:B 0 3) (b4:B 0 5) (b5:B 0 6) (b8:B 1 4) (b12:B 2 4) (b15:B 3 4) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x294932 h b2 b4 b15 b18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x557092 h b2 b5 b15 b19)
  have b11:B 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_left (fun r11 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x655562 h r1 r3 r6 r7 r17 r19)
  exact f1x35136 h b6 b8 b11 b15
end A5.App.FQuadStar
