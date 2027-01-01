import A5AppFiveStarT21
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t246 (r0:R 0 1) (r13:R 2 5) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t247 h r0 r13 r17 b11 b12 b15
  · exact t254 h r0 r13 b11 b12 b15 b17
theorem t245 (r0:R 0 1) (b11:B 2 3) (b12:B 2 4) (b15:B 3 4) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t246 h r0 r13 b11 b12 b15
  · exact t261 h r0 b11 b12 b13 b15
theorem t244 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r15:R 3 4) (r18:R 4 5) (b2:B 0 3) (b7:B 1 3) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x6528 h b7 b8 b11 b12)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x164129 h r0 r5 r8 r15 r17)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x147462 h b1 b2 b14 b17)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x270595 h r0 r1 r8 r13 r18)
  exact f1x221184 h b13 b14 b16 b17
theorem t243 (r0:R 0 1) (r3:R 0 4) (r5:R 0 6) (r7:R 1 3) (r15:R 3 4) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x295057 h r0 r4 r7 r15 r18)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x557217 h r0 r5 r7 r15 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x33960 h r3 r5 r7 r10 r15)
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x67602 h b1 b4 b11 b16)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x32970 h r1 r3 r6 r7 r15)
  exact f1x529472 h b6 b10 b12 b19
theorem t242 (r0:R 0 1) (r15:R 3 4) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x18468 h b2 b5 b11 b14)
  rcases h.co 1 3 (by decide) (by decide) with r7|b7
  · exact t243 h r0 r3 r5 r7 r15 r18 b2 b11 b12 b14 b16
  · exact t244 h r0 r3 r5 r15 r18 b2 b7 b11 b12 b14 b16
theorem t241 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r15:R 3 4) (r18:R 4 5) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x295057 h r0 r4 r7 r15 r18)
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x303296 h r6 r7 r13 r15 r18)
  exact f1x13056 h b8 b9 b12 b13
theorem t240 (r0:R 0 1) (r2:R 0 3) (r6:R 1 2) (r8:R 1 4) (r15:R 3 4) (r18:R 4 5) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x33094 h r1 r2 r6 r8 r15)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x67602 h b1 b4 b11 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x295057 h r0 r4 r7 r15 r18)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10880 h b7 b9 b11 b13)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x270409 h r0 r3 r6 r13 r18)
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x540682 h b1 b3 b14 b19)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x655621 h r0 r2 r8 r17 r19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x558085 h r0 r2 r10 r15 r19)
  exact f1x19584 h b7 b10 b11 b14
theorem t239 (r0:R 0 1) (r2:R 0 3) (r15:R 3 4) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x295429 h r0 r2 r9 r15 r18)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  rcases h.co 1 4 (by decide) (by decide) with r8|b8
  · exact t240 h r0 r2 r6 r8 r15 r18 b9 b11 b12 b14 b16
  · exact t241 h r0 r2 r6 r15 r18 b8 b9 b11 b12 b14 b16
theorem t238 (r0:R 0 1) (r15:R 3 4) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b14:B 2 6) (b16:B 3 5) : False:=by
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t239 h r0 r2 r15 r18 b11 b12 b14 b16
  · exact t242 h r0 r15 r18 b2 b11 b12 b14 b16
theorem t237 (r0:R 0 1) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b1:B 0 2) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x67602 h b1 b4 b11 b16)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x295057 h r0 r4 r7 r15 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x787473 h r0 r4 r10 r18 r19)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x133154 h b1 b5 b11 b17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x786977 h r0 r5 r9 r18 r19)
  exact f1x198144 h b9 b10 b16 b17
theorem t236 (r0:R 0 1) (r1:R 0 2) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (r19:R 4 6) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x540931 h r0 r1 r8 r14 r19)
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x573446 h r1 r2 r14 r15 r19)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x802834 h r1 r4 r14 r18 r19)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x540745 h r0 r3 r6 r14 r19)
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10260 h b2 b4 b11 b13)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x794658 h r1 r5 r13 r18 r19)
  exact f1x196656 h b4 b5 b16 b17
theorem t235 (r0:R 0 1) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) (b17:B 3 6) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x661504 h b11 b12 b17 b19)
  rcases h.co 0 2 (by decide) (by decide) with r1|b1
  · exact t236 h r0 r1 r14 r15 r18 r19 b11 b12 b16 b17
  · exact t237 h r0 r14 r15 r18 r19 b1 b11 b12 b16 b17
end A5.App.FFiveStar
