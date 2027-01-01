import A5AppQuadStarT89
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t110 (r4:R 0 5) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b17:B 3 6) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x567344 h r4 r5 r11 r13 r15 r19)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x568832 h r9 r10 r11 r13 r15 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x131233 h b0 b5 b7 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x43281 h r0 r4 r8 r11 r13 r15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x560131 h r0 r1 r10 r11 r15 r19)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x623633 h r0 r4 r10 r15 r16 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x198 h b1 b2 b6 b7)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297041 h r0 r4 r6 r11 r15 r18)
  exact f1x328064 h b7 b8 b16 b18
theorem t109 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b2:B 0 3) (b7:B 1 3) (b17:B 3 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t110 h r4 r10 r11 r13 r15 r19 b2 b7 b17
  · exact t111 h r4 r10 r13 r15 r19 b2 b7 b11 b17
theorem t108 (r2:R 0 3) (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b7:B 1 3) (b17:B 3 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x558612 h r2 r4 r9 r10 r15 r19)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x581652 h r2 r4 r13 r14 r15 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x147648 h b6 b7 b14 b17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x41300 h r2 r4 r6 r8 r13 r15)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x558150 h r1 r2 r6 r10 r15 r19)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x631872 h r6 r10 r13 r15 r16 r19)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x328064 h b7 b8 b16 b18)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x303173 h r0 r2 r6 r13 r15 r18)
  have r11:R 2 3:=(h.co 2 3 (by decide) (by decide)).resolve_right (fun b11 => f1x2179 h b0 b1 b7 b11)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x796708 h r2 r5 r11 r13 r18 r19)
  exact f1x131233 h b0 b5 b7 b17
theorem t107 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b7:B 1 3) (b17:B 3 6) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t108 h r2 r4 r10 r13 r15 r19 b7 b17
  · exact t109 h r4 r10 r13 r15 r19 b2 b7 b17
theorem t106 (r4:R 0 5) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b7:B 1 3) (b17:B 3 6) : False:=by
  rcases h.co 3 4 (by decide) (by decide) with r15|b15
  · exact t107 h r4 r10 r13 r15 r19 b7 b17
  · exact t114 h r4 r10 r13 r19 b7 b15 b17
theorem t105 (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x66053 h b0 b2 b9 b16)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x37522 h r1 r4 r7 r9 r12 r15)
  exact f1x147462 h b1 b2 b14 b17
theorem t104 (r2:R 0 3) (r4:R 0 5) (r6:R 1 2) (r7:R 1 3) (r10:R 1 6) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b0:B 0 1) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266452 h r2 r4 r6 r7 r12 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12692 h r2 r4 r7 r8 r12 r13)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x37460 h r2 r4 r6 r9 r12 r15)
  exact f1x262665 h b0 b3 b9 b18
theorem t103 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b3:B 0 4) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x20520 h b3 b5 b12 b14)
  have b0:B 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_left (fun r0 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x603264 h r7 r10 r12 r13 r16 r19)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x16481 h b0 b5 b6 b14)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x163880 h b3 b5 b15 b17)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t104 h r2 r4 r6 r7 r10 r12 r13 r15 r19 b0 b3 b5 b14 b16 b17
  · exact t105 h r4 r6 r7 r10 r12 r13 r15 r19 b0 b2 b3 b5 b14 b16 b17
theorem t102 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b5:B 0 6) (b6:B 1 2) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x133154 h b1 b5 b11 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303235 h r0 r1 r7 r13 r15 r18)
  exact f1x333824 h b11 b12 b16 b18
theorem t101 (r0:R 0 1) (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r11:R 2 3) (r13:R 2 5) (r15:R 3 4) (r19:R 4 6) (b5:B 0 6) (b6:B 1 2) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x272521 h r0 r3 r7 r11 r13 r18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x43281 h r0 r4 r8 r11 r13 r15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x43529 h r0 r3 r9 r11 r13 r15)
  exact f1x266816 h b6 b9 b12 b18
theorem t100 (r3:R 0 4) (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x533592 h r3 r4 r6 r10 r13 r19)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x591000 h r3 r4 r7 r10 r16 r19)
  have r0:R 0 1:=(h.co 0 1 (by decide) (by decide)).resolve_right (fun b0 => f1x16481 h b0 b5 b6 b14)
  have b12:B 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_left (fun r12 => f0x537617 h r0 r4 r10 r12 r13 r19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t101 h r0 r3 r4 r7 r10 r11 r13 r15 r19 b5 b6 b12 b14 b16 b17
  · exact t102 h r0 r3 r4 r7 r10 r13 r15 r19 b5 b6 b11 b12 b14 b16 b17
theorem t99 (r4:R 0 5) (r7:R 1 3) (r10:R 1 6) (r13:R 2 5) (r19:R 4 6) (b5:B 0 6) (b14:B 2 6) (b17:B 3 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t100 h r3 r4 r7 r10 r13 r19 b5 b14 b17
  · exact t103 h r4 r7 r10 r13 r19 b3 b5 b14 b17
end A5.App.FQuadStar
