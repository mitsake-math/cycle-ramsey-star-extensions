import A5AppFiveStarT22
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t234 (r0:R 0 1) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b2:B 0 3) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x6156 h b2 b3 b11 b12)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x164873 h r0 r3 r10 r15 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x180234 h r1 r3 r14 r15 r17)
  exact f1x73734 h b1 b2 b13 b16
theorem t233 (r0:R 0 1) (r2:R 0 3) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b16:B 3 5) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x147525 h r0 r2 r6 r14 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x295429 h r0 r2 r9 r15 r18)
  exact f1x68160 h b6 b9 b11 b16
theorem t232 (r0:R 0 1) (r14:R 2 6) (r15:R 3 4) (r17:R 3 6) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x450560 h r13 r14 r15 r17 r18)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t233 h r0 r2 r14 r15 r17 r18 b11 b12 b13 b16
  · exact t234 h r0 r14 r15 r17 r18 b2 b11 b12 b13 b16
theorem t231 (r0:R 0 1) (r14:R 2 6) (r15:R 3 4) (r18:R 4 5) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t232 h r0 r14 r15 r17 r18 b11 b12 b16
  · exact t235 h r0 r14 r15 r18 b11 b12 b16 b17
theorem t230 (r0:R 0 1) (r15:R 3 4) (b11:B 2 3) (b12:B 2 4) (b16:B 3 5) : False:=by
  have r18:R 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_right (fun b18 => f1x333824 h b11 b12 b16 b18)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t231 h r0 r14 r15 r18 b11 b12 b16
  · exact t238 h r0 r15 r18 b11 b12 b14 b16
theorem t229 (r0:R 0 1) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b3:B 0 4) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x12312 h b3 b4 b12 b13)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x98577 h r0 r4 r8 r15 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x197649 h r0 r4 r10 r16 r17)
  have r5:R 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_right (fun b5 => f1x1320 h b3 b5 b8 b10)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x197153 h r0 r5 r9 r16 r17)
  exact f1x13056 h b8 b9 b12 b13
theorem t228 (r0:R 0 1) (r3:R 0 4) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x98825 h r0 r3 r9 r15 r16)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x164873 h r0 r3 r10 r15 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x10880 h b7 b9 b11 b13)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x327817 h r0 r3 r7 r16 r18)
  exact f1x787968 h b9 b10 b18 b19
theorem t227 (r0:R 0 1) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b13:B 2 5) (b19:B 4 6) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t228 h r0 r3 r15 r16 r17 b11 b12 b13 b19
  · exact t229 h r0 r15 r16 r17 b3 b11 b12 b13 b19
theorem t226 (r0:R 0 1) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b5:B 0 6) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r1:R 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_right (fun b1 => f1x528418 h b1 b5 b12 b19)
  have b7:B 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_left (fun r7 => f0x73859 h r0 r1 r7 r13 r16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x106506 h r1 r3 r13 r15 r16)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x6156 h b2 b3 b11 b12)
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x73797 h r0 r2 r6 r13 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303110 h r1 r2 r13 r15 r18)
  have r14:R 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_right (fun b14 => f1x20520 h b3 b5 b12 b14)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x213010 h r1 r4 r14 r16 r17)
  exact f1x786480 h b4 b5 b18 b19
theorem t225 (r0:R 0 1) (r5:R 0 6) (r7:R 1 3) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b6:B 1 2) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x330 h b1 b3 b6 b8)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x327817 h r0 r3 r7 r16 r18)
  exact f1x266816 h b6 b9 b12 b18
theorem t224 (r0:R 0 1) (r5:R 0 6) (r6:R 1 2) (r7:R 1 3) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b1:B 0 2) (b8:B 1 4) (b9:B 1 5) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have b2:B 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_left (fun r2 => f0x73797 h r0 r2 r6 r13 r16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303296 h r6 r7 r13 r15 r18)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x205888 h r6 r10 r13 r16 r17)
  exact f1x787968 h b9 b10 b18 b19
theorem t223 (r0:R 0 1) (r5:R 0 6) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (r17:R 3 6) (b11:B 2 3) (b12:B 2 4) (b19:B 4 6) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x164129 h r0 r5 r8 r15 r17)
  have b9:B 1 5:=(h.co 1 5 (by decide) (by decide)).resolve_left (fun r9 => f0x197153 h r0 r5 r9 r16 r17)
  have b1:B 0 2:=(h.co 0 2 (by decide) (by decide)).resolve_left (fun r1 => f0x204834 h r1 r5 r13 r16 r17)
  have r7:R 1 3:=(h.co 1 3 (by decide) (by decide)).resolve_right (fun b7 => f1x6528 h b7 b8 b11 b12)
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t224 h r0 r5 r6 r7 r13 r15 r16 r17 b1 b8 b9 b11 b12 b19
  · exact t225 h r0 r5 r7 r13 r15 r16 r17 b1 b6 b8 b9 b11 b12 b19
end A5.App.FFiveStar
