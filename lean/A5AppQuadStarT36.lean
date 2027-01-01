import A5AppQuadStarT35
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t758 (r5:R 0 6) (r9:R 1 5) (b4:B 0 5) (b11:B 2 3) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x10260 h b2 b4 b11 b13)
  rcases h.co 2 4 (by decide) (by decide) with r12|b12
  · exact t759 h r1 r2 r5 r9 r12 b4 b11 b13 b16
  · exact t766 h r1 r2 r5 r9 b4 b11 b12 b13 b16
theorem t757 (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x528612 h r2 r5 r6 r7 r12 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x37988 h r2 r5 r6 r10 r12 r15)
  exact f1x525321 h b0 b3 b10 b19
theorem t756 (r1:R 0 2) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x557282 h r1 r5 r6 r7 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x38050 h r1 r5 r7 r10 r12 r15)
  exact f1x525321 h b0 b3 b10 b19
theorem t755 (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x8273 h b0 b4 b6 b13)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x65681 h b0 b4 b7 b16)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t756 h r1 r5 r6 r7 r9 r11 r12 r15 b0 b3 b4 b13 b16
  · exact t757 h r5 r6 r7 r9 r11 r12 r15 b0 b1 b3 b4 b13 b16
theorem t754 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x73734 h b1 b2 b13 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x268805 h r0 r2 r9 r11 r12 r18)
  exact f1x270346 h b1 b3 b13 b18
theorem t753 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b8:B 1 4) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x270656 h b6 b8 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x559201 h r0 r5 r6 r11 r15 r19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x168033 h r0 r5 r6 r12 r15 r17)
  exact f1x983040 h b16 b17 b18 b19
theorem t752 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x137505 h r0 r5 r8 r11 r12 r17)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x51489 h r0 r5 r8 r11 r14 r15)
  exact f1x221184 h b13 b14 b16 b17
theorem t751 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x297475 h r0 r1 r9 r11 r15 r18)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x327692 h b2 b3 b16 b18)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t752 h r0 r1 r2 r5 r8 r9 r11 r12 r15 b3 b4 b13 b16 b18
  · exact t753 h r0 r1 r2 r5 r9 r11 r12 r15 b3 b4 b8 b13 b16 b18
theorem t750 (r0:R 0 1) (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (r12:R 2 4) (r15:R 3 4) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t751 h r0 r1 r5 r9 r11 r12 r15 b3 b4 b13 b16
  · exact t754 h r0 r5 r9 r11 r12 r15 b1 b3 b4 b13 b16
theorem t749 (r5:R 0 6) (r9:R 1 5) (r11:R 2 3) (b3:B 0 4) (b4:B 0 5) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r12:R 2 4:=(h.co 2 4 (by decide) (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have r15:R 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_right (fun b15 => f1x98328 h b3 b4 b15 b16)
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t750 h r0 r5 r9 r11 r12 r15 b3 b4 b13 b16
  · exact t755 h r5 r9 r11 r12 r15 b0 b3 b4 b13 b16
theorem t748 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r15:R 3 4) (b4:B 0 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r17:R 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_right (fun b17 => f1x221184 h b13 b14 b16 b17)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x426529 h r0 r5 r9 r15 r17 r18)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x266258 h b1 b4 b12 b18)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x270656 h b6 b8 b13 b18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x657667 h r0 r1 r8 r11 r17 r19)
  exact f1x811008 h b13 b14 b18 b19
theorem t747 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r9:R 1 5) (r11:R 2 3) (r14:R 2 6) (r15:R 3 4) (b4:B 0 5) (b6:B 1 2) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x542857 h r0 r3 r7 r11 r14 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x51489 h r0 r5 r8 r11 r14 r15)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x52233 h r0 r3 r10 r11 r14 r15)
  exact f1x529472 h b6 b10 b12 b19
end A5.App.FQuadStar
