import A5AppQuadSixT08
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t212 (r1:R 0 2) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (b0:B 0 1) (b8:B 1 5) (b13:B 3 5) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x8453 h b0 b2 b8 b13)
  rcases h.co 4 5 (by decide) with r14|b14
  · exact t213 h r1 r2 r3 r5 r6 r14 b0 b8 b13
  · exact t214 h r1 r2 r3 r5 r6 b0 b8 b13 b14
theorem t211 (r1:R 0 2) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r13:R 3 5) (b0:B 0 1) (b4:B 0 5) (b8:B 1 5) (b14:B 4 5) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x16529 h b0 b4 b7 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x10442 h r1 r3 r6 r7 r11 r13)
  exact f1x18704 h b4 b8 b11 b14
theorem t210 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r13:R 3 5) (b0:B 0 1) (b7:B 1 4) (b8:B 1 5) (b10:B 2 4) (b14:B 4 5) : False:=by
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x3456 h b7 b8 b10 b11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6264 h r3 r4 r5 r6 r11 r12)
  exact f1x21632 h b7 b10 b12 b14
theorem t209 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r13:R 3 5) (b0:B 0 1) (b8:B 1 5) (b10:B 2 4) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x12466 h r1 r4 r5 r7 r12 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x10442 h r1 r3 r6 r7 r11 r13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x8888 h r3 r4 r5 r7 r9 r13)
  exact f1x23040 h b9 b11 b12 b14
theorem t208 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r13:R 3 5) (b0:B 0 1) (b8:B 1 5) (b14:B 4 5) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x9336 h r3 r4 r5 r6 r10 r13)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t209 h r1 r3 r4 r5 r6 r7 r13 b0 b8 b10 b14
  · exact t210 h r1 r3 r4 r5 r6 r13 b0 b7 b8 b10 b14
theorem t207 (r1:R 0 2) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (r13:R 3 5) (b0:B 0 1) (b8:B 1 5) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x24682 h r1 r3 r5 r6 r13 r14)
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t208 h r1 r3 r4 r5 r6 r13 b0 b8 b14
  · exact t211 h r1 r3 r5 r6 r13 b0 b4 b8 b14
theorem t206 (r1:R 0 2) (r3:R 0 4) (r5:R 1 2) (r6:R 1 3) (b0:B 0 1) (b8:B 1 5) : False:=by
  rcases h.co 3 5 (by decide) with r13|b13
  · exact t207 h r1 r3 r5 r6 r13 b0 b8
  · exact t212 h r1 r3 r5 r6 b0 b8 b13
theorem t205 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (b0:B 0 1) (b8:B 1 5) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t206 h r1 r3 r5 r6 b0 b8
  · exact t215 h r1 r3 r6 b0 b5 b8
theorem t204 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) (b9:B 2 3) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x549 h b0 b2 b5 b9)
  have r11:R 2 5:=(h.co 2 5 (by decide)).resolve_right (fun b11 => f1x2580 h b2 b4 b9 b11)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x6474 h r1 r3 r6 r8 r11 r12)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x4229 h b0 b2 b7 b12)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x10442 h r1 r3 r6 r7 r11 r13)
  exact f1x12804 h b2 b9 b12 b13
theorem t203 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17226 h r1 r3 r6 r8 r9 r14)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x16529 h b0 b4 b7 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9098 h r1 r3 r7 r8 r9 r13)
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x20500 h b2 b4 b12 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x6474 h r1 r3 r6 r8 r11 r12)
  exact f1x26640 h b4 b11 b13 b14
theorem t202 (r1:R 0 2) (r3:R 0 4) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b2:B 0 3) (b4:B 0 5) : False:=by
  rcases h.co 2 3 (by decide) with r9|b9
  · exact t203 h r1 r3 r6 r8 r9 b0 b2 b4
  · exact t204 h r1 r3 r6 r8 b0 b2 b4 b9
theorem t201 (r1:R 0 2) (r3:R 0 4) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r8:R 1 5) (b0:B 0 1) (b2:B 0 3) (b9:B 2 3) (b12:B 3 4) : False:=by
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x4229 h b0 b2 b7 b12)
  have r13:R 3 5:=(h.co 3 5 (by decide)).resolve_right (fun b13 => f1x12804 h b2 b9 b12 b13)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x24682 h r1 r3 r5 r6 r13 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x9426 h r1 r4 r6 r7 r10 r13)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x10442 h r1 r3 r6 r7 r11 r13)
  exact f1x23040 h b9 b11 b12 b14
end A5.App.FQuadSix
