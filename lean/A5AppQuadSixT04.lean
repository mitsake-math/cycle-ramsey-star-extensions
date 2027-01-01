import A5AppQuadSixT03
namespace A5.App.FQuadSix
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t272 (r2:R 0 3) (r5:R 1 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 0 4 (by decide) with r3|b3
  · exact t273 h r2 r3 r5 b0 b1
  · exact t294 h r2 r5 b0 b1 b3
theorem t271 (r2:R 0 3) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 2 (by decide) with r5|b5
  · exact t272 h r2 r5 b0 b1
  · exact t301 h r2 b0 b1 b5
theorem t270 (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t271 h r2 b0 b1
  · exact t310 h b0 b1 b2
theorem t269 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r8:R 1 5) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x24768 h b6 b7 b13 b14)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x17196 h r2 r3 r5 r8 r9 r14)
  exact f1x12864 h b6 b9 b12 b13
theorem t268 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r5:R 1 2) (r8:R 1 5) (r13:R 3 5) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b12:B 3 4) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x9516 h r2 r3 r5 r8 r10 r13)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x1728 h b6 b7 b9 b10)
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x17196 h r2 r3 r5 r8 r9 r14)
  exact f1x21632 h b7 b10 b12 b14
theorem t267 (r1:R 0 2) (r5:R 1 2) (r8:R 1 5) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) (b12:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x4169 h b0 b3 b6 b12)
  have r2:R 0 3:=(h.co 0 3 (by decide)).resolve_right (fun b2 => f1x4229 h b0 b2 b7 b12)
  rcases h.co 3 5 (by decide) with r13|b13
  · exact t268 h r1 r2 r3 r5 r8 r13 b0 b6 b7 b12
  · exact t269 h r1 r2 r3 r5 r8 b0 b6 b7 b12 b13
theorem t266 (r1:R 0 2) (r5:R 1 2) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b2:B 0 3) (b6:B 1 3) (b7:B 1 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide)).resolve_right (fun b3 => f1x204 h b2 b3 b6 b7)
  have b13:B 3 5:=(h.co 3 5 (by decide)).resolve_left (fun r13 => f0x12586 h r1 r3 r5 r8 r12 r13)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x8273 h b0 b4 b6 b13)
  have b9:B 2 3:=(h.co 2 3 (by decide)).resolve_left (fun r9 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x8772 h b2 b6 b9 b13
theorem t265 (r1:R 0 2) (r2:R 0 3) (r5:R 1 2) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) : False:=by
  have b14:B 4 5:=(h.co 4 5 (by decide)).resolve_left (fun r14 => f0x20774 h r1 r2 r5 r8 r12 r14)
  have r4:R 0 5:=(h.co 0 5 (by decide)).resolve_right (fun b4 => f1x16529 h b0 b4 b7 b14)
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x5428 h r2 r4 r5 r8 r10 r12)
  have r9:R 2 3:=(h.co 2 3 (by decide)).resolve_right (fun b9 => f1x1728 h b6 b7 b9 b10)
  have b3:B 0 4:=(h.co 0 4 (by decide)).resolve_left (fun r3 => f0x4920 h r3 r4 r5 r8 r9 r12)
  exact f1x17544 h b3 b7 b10 b14
theorem t264 (r1:R 0 2) (r5:R 1 2) (r8:R 1 5) (r12:R 3 4) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) : False:=by
  rcases h.co 0 3 (by decide) with r2|b2
  · exact t265 h r1 r2 r5 r8 r12 b0 b6 b7
  · exact t266 h r1 r5 r8 r12 b0 b2 b6 b7
theorem t263 (r1:R 0 2) (b0:B 0 1) (b6:B 1 3) (b7:B 1 4) : False:=by
  have r8:R 1 5:=(h.co 1 5 (by decide)).resolve_right (fun b8 => f1x449 h b0 b6 b7 b8)
  have r5:R 1 2:=(h.co 1 2 (by decide)).resolve_right (fun b5 => f1x225 h b0 b5 b6 b7)
  rcases h.co 3 4 (by decide) with r12|b12
  · exact t264 h r1 r5 r8 r12 b0 b6 b7
  · exact t267 h r1 r5 r8 b0 b6 b7 b12
theorem t262 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 4) (r9:R 2 3) (b0:B 0 1) (b6:B 1 3) (b8:B 1 5) (b12:B 3 4) (b13:B 3 5) : False:=by
  have r14:R 4 5:=(h.co 4 5 (by decide)).resolve_right (fun b14 => f1x20800 h b6 b8 b12 b14)
  have b5:B 1 2:=(h.co 1 2 (by decide)).resolve_left (fun r5 => f0x17076 h r2 r4 r5 r7 r9 r14)
  exact f1x353 h b0 b5 b6 b8
theorem t261 (r1:R 0 2) (r2:R 0 3) (r3:R 0 4) (r4:R 0 5) (r7:R 1 4) (r8:R 1 5) (r9:R 2 3) (b0:B 0 1) (b6:B 1 3) (b12:B 3 4) (b13:B 3 5) : False:=by
  have b10:B 2 4:=(h.co 2 4 (by decide)).resolve_left (fun r10 => f0x1940 h r2 r4 r7 r8 r9 r10)
  have b11:B 2 5:=(h.co 2 5 (by decide)).resolve_left (fun r11 => f0x2956 h r2 r3 r7 r8 r9 r11)
  exact f1x15360 h b10 b11 b12 b13
end A5.App.FQuadSix
