import A5AppQuadStarT53
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t542 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r17:R 3 6) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b19:B 4 6) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x540992 h b6 b8 b14 b19)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x575488 h b11 b14 b15 b19)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x37522 h r1 r4 r7 r9 r12 r15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x164656 h r4 r5 r8 r9 r15 r17)
  exact f1x1122 h b1 b5 b6 b10
theorem t541 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x270346 h b1 b3 b13 b18)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x656024 h r3 r4 r7 r9 r17 r19)
  exact f1x26112 h b9 b10 b13 b14
theorem t540 (r0:R 0 1) (r4:R 0 5) (r5:R 0 6) (r7:R 1 3) (r12:R 2 4) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45201 h r0 r4 r7 r12 r13 r15)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x537121 h r0 r5 r9 r12 r13 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x667668 h r2 r4 r12 r13 r17 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x77961 h r0 r3 r7 r12 r13 r16)
  exact f1x68160 h b6 b9 b11 b16
theorem t539 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (r17:R 3 6) (r19:R 4 6) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x659587 h r0 r1 r7 r12 r17 r19)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x917649 h r0 r4 r7 r17 r18 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1122 h b1 b5 b6 b10)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t540 h r0 r4 r5 r7 r12 r13 r17 r19 b1 b6 b10 b11 b14 b18
  · exact t541 h r0 r4 r5 r7 r12 r17 r19 b1 b6 b10 b11 b13 b14 b18
theorem t538 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (b6:B 1 2) (b10:B 1 6) (b11:B 2 3) (b14:B 2 6) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x134208 h b6 b10 b11 b17)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t539 h r0 r4 r7 r12 r17 r19 b6 b10 b11 b14
  · exact t542 h r0 r4 r7 r12 r17 b6 b10 b11 b14 b19
theorem t537 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (b6:B 1 2) (b10:B 1 6) (b13:B 2 5) (b14:B 2 6) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x270656 h b6 b8 b13 b18)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x26112 h b9 b10 b13 b14)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x6932 h r2 r4 r8 r9 r11 r12)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x6808 h r3 r4 r7 r9 r11 r12)
  exact f1x327692 h b2 b3 b16 b18
theorem t536 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (b6:B 1 2) (b8:B 1 4) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540992 h b6 b8 b14 b19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x530593 h r0 r5 r7 r11 r12 r19)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x1122 h b1 b5 b6 b10)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x659587 h r0 r1 r7 r12 r17 r19)
  exact f1x165120 h b8 b10 b15 b17
theorem t535 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r8:R 1 4) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) (b15:B 3 4) (b18:B 4 5) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x71953 h r0 r4 r8 r11 r12 r16)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x12692 h r2 r4 r7 r8 r12 r13)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x10648 h r3 r4 r7 r8 r11 r13)
  exact f1x327692 h b2 b3 b16 b18
theorem t534 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (r13:R 2 5) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) (b18:B 4 5) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x45201 h r0 r4 r7 r12 r13 r15)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t535 h r0 r4 r7 r8 r11 r12 r13 b6 b10 b14 b15 b18
  · exact t536 h r0 r4 r7 r11 r12 r13 b6 b8 b10 b14 b15 b18
theorem t533 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r11:R 2 3) (r12:R 2 4) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268433 h r0 r4 r7 r11 r12 r18)
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t534 h r0 r4 r7 r11 r12 r13 b6 b10 b14 b18
  · exact t537 h r0 r4 r7 r11 r12 b6 b10 b13 b14 b18
theorem t532 (r0:R 0 1) (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t533 h r0 r4 r7 r11 r12 b6 b10 b14
  · exact t538 h r0 r4 r7 r12 b6 b10 b11 b14
theorem t531 (r4:R 0 5) (r7:R 1 3) (r12:R 2 4) (b6:B 1 2) (b10:B 1 6) (b14:B 2 6) : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t532 h r0 r4 r7 r12 b6 b10 b14
  · exact t543 h r4 r7 r12 b0 b6 b10 b14
end A5.App.FQuadStar
