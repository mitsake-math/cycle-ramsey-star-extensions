import A5AppQuadSixT05
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t248 (r1:R 0 2) (r2:R 0 3) (r5:R 1 2) (r7:R 1 4) (r8:R 1 5) (r13:R 3 5) (b0:B 0 1) (b3:B 0 4) (b6:B 1 3) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4169 h b0 b3 b6 b12)
  have b4:B 0 5:=(h.co 0 5 (by decide)).resolve_left (fun r4 => f0x12466 h r1 r4 r5 r7 r12 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6534 h r1 r2 r7 r8 r11 r12)
  exact f1x3096 h b3 b4 b10 b11
theorem t247 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r7:R 1 4) (r8:R 1 5) (r13:R 3 5) (b0:B 0 1) (b6:B 1 3) (b10:B 2 4) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x12586 h r1 r3 r5 r8 r12 r13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x10412 h r2 r3 r5 r7 r11 r13)
  exact f1x23040 h b9 b11 b12 b14
theorem t246 (r1:R 0 2) (r2:R 0 3) (r5:R 1 2) (r7:R 1 4) (r8:R 1 5) (r13:R 3 5) (b0:B 0 1) (b6:B 1 3) (b14:B 4 5) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x9606 h r1 r2 r7 r8 r10 r13)
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t247 h r1 r2 r3 r5 r7 r8 r13 b0 b6 b10 b14
  · exact t248 h r1 r2 r5 r7 r8 r13 b0 b3 b6 b10 b14
theorem t245 (r1:R 0 2) (r2:R 0 3) (r5:R 1 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b6:B 1 3) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x24742 h r1 r2 r5 r7 r13 r14)
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t246 h r1 r2 r5 r7 r8 r13 b0 b6 b14
  · exact t249 h r1 r2 r5 r7 r13 b0 b6 b8 b14
theorem t244 (r1:R 0 2) (r5:R 1 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b6:B 1 3) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t245 h r1 r2 r5 r7 r13 b0 b6
  · exact t250 h r1 r5 r7 r13 b0 b2 b6
theorem t243 (r1:R 0 2) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b6:B 1 3) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t244 h r1 r5 r7 r13 b0 b6
  · exact t253 h r1 r7 r13 b0 b5 b6
theorem t242 (r1:R 0 2) (r7:R 1 4) (b0:B 0 1) (b6:B 1 3) : False:=by
  rcases h.co 3 5 (by decide) with r13|b13
  · exact t243 h r1 r7 r13 b0 b6
  · exact t256 h r1 r7 b0 b6 b13
theorem t241 (r1:R 0 2) (b0:B 0 1) (b6:B 1 3) : False:=by
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t242 h r1 r7 b0 b6
  · exact t263 h r1 b0 b6 b7
theorem t240 (r1:R 0 2) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x3096 h b3 b4 b10 b11)
  have b2:B 0 3:=(h.co 0 3 (by decide)).resolve_left (fun r2 => f0x6534 h r1 r2 r7 r8 r11 r12)
  exact f1x29 h b0 b2 b3 b4
theorem t239 (r1:R 0 2) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b3:B 0 4) (b10:B 2 4) (b14:B 4 5) : False:=by
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x12466 h r1 r4 r5 r7 r12 r13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x5010 h r1 r4 r7 r8 r9 r12)
  exact f1x26112 h b9 b10 b13 b14
theorem t238 (r1:R 0 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b3:B 0 4) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x1065 h b0 b3 b5 b10)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x21512 h b3 b10 b12 b14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x17544 h b3 b7 b10 b14)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t239 h r1 r4 r5 r6 r7 r8 r12 b0 b3 b10 b14
  · exact t240 h r1 r5 r6 r7 r8 r12 b0 b3 b4 b10 b14
theorem t237 (r1:R 0 2) (r6:R 1 3) (r8:R 1 5) (r10:R 2 4) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b14:B 4 5) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x16529 h b0 b4 b7 b14)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x29 h b0 b2 b3 b4)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9606 h r1 r2 r7 r8 r10 r13)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x12312 h b3 b4 b12 b13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6534 h r1 r2 r7 r8 r11 r12)
  exact f1x26640 h b4 b11 b13 b14
end A5.App.FQuadSix
