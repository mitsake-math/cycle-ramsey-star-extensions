import A5AppFiveStarT19
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t270 (r0:R 0 1) (r3:R 0 4) (r14:R 2 6) (r16:R 3 5) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x540745 h r0 r3 r6 r14 r19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x327817 h r0 r3 r7 r16 r18)
  exact f1x37056 h b6 b7 b12 b15
theorem t269 (r0:R 0 1) (r16:R 3 5) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x184320 h b12 b14 b15 b17)
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t270 h r0 r3 r14 r16 r18 r19 b11 b12 b13 b15 b17
  · exact t271 h r0 r14 r16 r18 r19 b3 b11 b12 b13 b15 b17
theorem t268 (r0:R 0 1) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x147587 h r0 r1 r7 r14 r17)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x213010 h r1 r4 r14 r16 r17)
  exact f1x10260 h b2 b4 b11 b13
theorem t267 (r0:R 0 1) (r2:R 0 3) (r14:R 2 6) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b19:B 4 6) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x147525 h r0 r2 r6 r14 r17)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x327941 h r0 r2 r8 r16 r18)
  exact f1x35136 h b6 b8 b11 b15
theorem t266 (r0:R 0 1) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) (b19:B 4 6) : False:=by
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x575488 h b11 b14 b15 b19)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t267 h r0 r2 r14 r16 r17 r18 b11 b12 b13 b15 b19
  · exact t268 h r0 r14 r16 r17 r18 b2 b11 b12 b13 b15 b19
theorem t265 (r0:R 0 1) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x36870 h b1 b2 b12 b15)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x327817 h r0 r3 r7 r16 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x458792 h r3 r5 r16 r17 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x720920 h r3 r4 r16 r17 r19)
  exact f1x10260 h b2 b4 b11 b13
theorem t264 (r0:R 0 1) (r2:R 0 3) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x327941 h r0 r2 r8 r16 r18)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x852004 h r2 r5 r16 r18 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x917524 h r2 r4 r17 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x12312 h b3 b4 b12 b13)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x327817 h r0 r3 r7 r16 r18)
  exact f1x6528 h b7 b8 b11 b12
theorem t263 (r0:R 0 1) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t264 h r0 r2 r16 r17 r18 r19 b11 b12 b13 b15
  · exact t265 h r0 r16 r17 r18 r19 b2 b11 b12 b13 b15
theorem t262 (r0:R 0 1) (r16:R 3 5) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  rcases h.co 4 6 (by decide) (by decide) with r19|b19
  · exact t263 h r0 r16 r17 r18 r19 b11 b12 b13 b15
  · exact t266 h r0 r16 r17 r18 b11 b12 b13 b15 b19
theorem t261 (r0:R 0 1) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b15:B 3 4) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x305152 h b11 b13 b15 b18)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x110592 h b12 b13 b15 b16)
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t262 h r0 r16 r17 r18 b11 b12 b13 b15
  · exact t269 h r0 r16 r18 b11 b12 b13 b15 b17
theorem t260 (r0:R 0 1) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x34826 h b1 b3 b11 b15)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x540745 h r0 r3 r6 r14 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x548888 h r3 r4 r13 r14 r19)
  exact f1x266258 h b1 b4 b12 b18
theorem t259 (r0:R 0 1) (r1:R 0 2) (r13:R 2 5) (r14:R 2 6) (r16:R 3 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) (b17:B 3 6) (b18:B 4 5) : False:=by
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x73859 h r0 r1 r7 r13 r16)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x540931 h r0 r1 r8 r14 r19)
  exact f1x6528 h b7 b8 b11 b12
end A5.App.FFiveStar
