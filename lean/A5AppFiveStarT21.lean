import A5AppFiveStarT20
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t258 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x333824 h b11 b12 b16 b18)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t259 h r0 r1 r13 r14 r16 r19 b11 b12 b15 b17 b18
  · exact t260 h r0 r13 r14 r16 r19 b1 b11 b12 b15 b17 b18
theorem t257 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x270409 h r0 r3 r6 r13 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x286760 h r3 r5 r13 r14 r18)
  exact f1x133154 h b1 b5 b11 b17
theorem t256 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x270595 h r0 r1 r8 r13 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x794658 h r1 r5 r13 r18 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x802834 h r1 r4 r14 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x163880 h b3 b5 b15 b17)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x270409 h r0 r3 r6 r13 r18)
  exact f1x35136 h b6 b8 b11 b15
theorem t255 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t256 h r0 r1 r13 r14 r18 r19 b11 b12 b15 b17
  · exact t257 h r0 r13 r14 r18 r19 b1 b11 b12 b15 b17
theorem t254 (r0:R 0 1) (r13:R 2 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 4 5 (by decide) (by decide) with r18|b18
  · exact t255 h r0 r13 r14 r18 r19 b11 b12 b15 b17
  · exact t258 h r0 r13 r14 r19 b11 b12 b15 b17 b18
theorem t253 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r13:R 2 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x528418 h b1 b5 b12 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x147525 h r0 r2 r6 r14 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x25121 h r0 r5 r9 r13 r14)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x90148 h r2 r5 r13 r14 r16)
  exact f1x68160 h b6 b9 b11 b16
theorem t252 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r13:R 2 5) (r17:R 3 6) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x655497 h r0 r3 r7 r17 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x655621 h r0 r2 r8 r17 r19)
  exact f1x6528 h b7 b8 b11 b12
theorem t251 (r0:R 0 1) (r13:R 2 5) (r17:R 3 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x36870 h b1 b2 b12 b15)
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t252 h r0 r2 r3 r13 r17 r19 b1 b11 b12 b15
  · exact t253 h r0 r2 r3 r13 r17 b1 b11 b12 b15 b19
theorem t250 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r17:R 3 6) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x37056 h b6 b7 b12 b15)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x6528 h b7 b8 b11 b12)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x270595 h r0 r1 r8 r13 r18)
  have r9:R 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_right (fun b9 => f1x295552 h b7 b9 b15 b18)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x8970 h r1 r3 r8 r9 r13)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x73797 h r0 r2 r6 r13 r16)
  exact f1x333824 h b11 b12 b16 b18
theorem t249 (r0:R 0 1) (r1:R 0 2) (r7:R 1 3) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x73859 h r0 r1 r7 r13 r16)
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x147587 h r0 r1 r7 r14 r17)
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x270595 h r0 r1 r8 r13 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x35136 h b6 b8 b11 b15)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x131298 h r1 r5 r6 r7 r17)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x270409 h r0 r3 r6 r13 r18)
  exact f1x20520 h b3 b5 b12 b14
theorem t248 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t249 h r0 r1 r7 r13 r17 b11 b12 b15
  · exact t250 h r0 r1 r13 r17 b7 b11 b12 b15
theorem t247 (r0:R 0 1) (r13:R 2 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t248 h r0 r1 r13 r17 b11 b12 b15
  · exact t251 h r0 r13 r17 b1 b11 b12 b15
end A5.App.FFiveStar
