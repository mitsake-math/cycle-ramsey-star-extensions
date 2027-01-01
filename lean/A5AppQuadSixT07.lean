import A5AppQuadSixT06
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t236 (r1:R 0 2) (r4:R 0 5) (r6:R 1 3) (r8:R 1 5) (r10:R 2 4) (b0:B 0 1) (b3:B 0 4) (b14:B 4 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5458 h r1 r4 r6 r8 r10 r12)
  have r7:R 1 4:=(h.co 1 4 (by decide)).resolve_right (fun b7 => f1x20616 h b3 b7 b12 b14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9426 h r1 r4 r6 r7 r10 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x24588 h b2 b3 b13 b14)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x3284 h r2 r4 r6 r7 r10 r11)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x1940 h r2 r4 r7 r8 r9 r10)
  exact f1x23040 h b9 b11 b12 b14
theorem t235 (r1:R 0 2) (r6:R 1 3) (r8:R 1 5) (r10:R 2 4) (b0:B 0 1) (b3:B 0 4) (b14:B 4 5) : False:=by
  rcases h.co 0 5 (by decide) with r4|b4
  · exact t236 h r1 r4 r6 r8 r10 b0 b3 b14
  · exact t237 h r1 r6 r8 r10 b0 b3 b4 b14
theorem t234 (r1:R 0 2) (r6:R 1 3) (b0:B 0 1) (b3:B 0 4) (b14:B 4 5) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x16649 h b0 b3 b8 b14)
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t235 h r1 r6 r8 r10 b0 b3 b14
  · exact t238 h r1 r6 r8 b0 b3 b10 b14
theorem t233 (r1:R 0 2) (r4:R 0 5) (r6:R 1 3) (r14:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) (b7:B 1 4) : False:=by
  have r12:R 3 4:=(h.co 3 4 (by decide)).resolve_right (fun b12 => f1x4229 h b0 b2 b7 b12)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x20594 h r1 r4 r5 r6 r12 r14)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x549 h b0 b2 b5 b9)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1065 h b0 b3 b5 b10)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x5458 h r1 r4 r6 r8 r10 r12)
  exact f1x417 h b0 b5 b7 b8
theorem t232 (r1:R 0 2) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (r14:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) : False:=by
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x17106 h r1 r4 r6 r7 r9 r14)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x549 h b0 b2 b5 b9)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x20594 h r1 r4 r5 r6 r12 r14)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1548 h b2 b3 b9 b10)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9426 h r1 r4 r6 r7 r10 r13)
  exact f1x12804 h b2 b9 b12 b13
theorem t231 (r1:R 0 2) (r6:R 1 3) (r14:R 4 5) (b0:B 0 1) (b2:B 0 3) (b3:B 0 4) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x29 h b0 b2 b3 b4)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t232 h r1 r4 r6 r7 r14 b0 b2 b3
  · exact t233 h r1 r4 r6 r14 b0 b2 b3 b7
theorem t230 (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b7:B 1 4) (b8:B 1 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x408 h b3 b4 b7 b8)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x417 h b0 b5 b7 b8)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x20594 h r1 r4 r5 r6 r12 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x17524 h r2 r4 r5 r6 r10 r14)
  exact f1x5256 h b3 b7 b10 b12
theorem t229 (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r8:R 1 5) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b7:B 1 4) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x17734 h r1 r2 r6 r8 r10 r14)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x1065 h b0 b3 b5 b10)
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x20774 h r1 r2 r5 r8 r12 r14)
  exact f1x5256 h b3 b7 b10 b12
theorem t228 (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b7:B 1 4) : False:=by
  rcases h.co 1 5 (by decide) with r8|b8
  · exact t229 h r1 r2 r6 r8 r14 b0 b3 b7
  · exact t230 h r1 r2 r6 r14 b0 b3 b7 b8
theorem t227 (r1:R 0 2) (r2:R 0 3) (r6:R 1 3) (r7:R 1 4) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b4:B 0 5) (b11:B 2 5) : False:=by
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x2097 h b0 b4 b5 b11)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x24742 h r1 r2 r5 r7 r13 r14)
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x3096 h b3 b4 b10 b11)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x17734 h r1 r2 r6 r8 r10 r14)
  exact f1x10512 h b4 b8 b11 b13
theorem t226 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r6:R 1 3) (r7:R 1 4) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b5:B 1 2) (b9:B 2 3) (b11:B 2 5) : False:=by
  have r10:R 2 4:=(h.co 2 4 (by decide)).resolve_right (fun b10 => f1x1065 h b0 b3 b5 b10)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x9426 h r1 r4 r6 r7 r10 r13)
  have b8:B 1 5:=(h.co 1 5 (by decide)).resolve_left (fun r8 => f0x17734 h r1 r2 r6 r8 r10 r14)
  exact f1x8992 h b5 b8 b9 b13
theorem t225 (r1:R 0 2) (r2:R 0 3) (r4:R 0 5) (r5:R 1 2) (r6:R 1 3) (r7:R 1 4) (r14:R 4 5) (b0:B 0 1) (b3:B 0 4) (b9:B 2 3) (b11:B 2 5) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x20594 h r1 r4 r5 r6 r12 r14)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x24742 h r1 r2 r5 r7 r13 r14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x17524 h r2 r4 r5 r6 r10 r14)
  exact f1x15360 h b10 b11 b12 b13
end A5.App.FQuadSix
