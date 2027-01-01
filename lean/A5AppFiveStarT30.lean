import A5AppFiveStarT29
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t150 (r0:R 0 1) (r4:R 0 5) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) : False:=by
  rcases h.co 3 6 (by decide) (by decide) with r17|b17
  · exact t151 h r0 r4 r12 r15 r17 b1 b11
  · exact t160 h r0 r4 r12 r15 b1 b11 b17
theorem t149 (r0:R 0 1) (r12:R 2 4) (r15:R 3 4) (b1:B 0 2) (b11:B 2 3) : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t150 h r0 r4 r12 r15 b1 b11
  · exact t167 h r0 r12 r15 b1 b4 b11
theorem t148 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b2:B 0 3) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) : False:=by
  have r4:R 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_right (fun b4 => f1x660 h b2 b4 b7 b9)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x12561 h r0 r4 r8 r12 r13)
  have b16:B 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_left (fun r16 => f0x102418 h r1 r4 r12 r15 r16)
  have r3:R 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_right (fun b3 => f1x396 h b2 b3 b7 b8)
  have r6:R 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_right (fun b6 => f1x68160 h b6 b9 b11 b16)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x266321 h r0 r4 r6 r12 r18)
  exact f1x328064 h b7 b8 b16 b18
theorem t147 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x1584 h b4 b5 b9 b10)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529411 h r0 r1 r10 r12 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t146 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r5:R 0 6) (r8:R 1 4) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) (b18:B 4 5) : False:=by
  have b14:B 2 6:=(h.co 2 6 (by decide) (by decide)).resolve_left (fun r14 => f0x20769 h r0 r5 r8 r12 r14)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x5410 h r1 r5 r8 r10 r12)
  exact f1x19584 h b7 b10 b11 b14
theorem t145 (r0:R 0 1) (r1:R 0 2) (r2:R 0 3) (r12:R 2 4) (r13:R 2 5) (r15:R 3 4) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) : False:=by
  have b6:B 1 2:=(h.co 1 2 (by decide) (by decide)).resolve_left (fun r6 => f0x36933 h r0 r2 r6 r12 r15)
  have b18:B 4 5:=(h.co 4 5 (by decide) (by decide)).resolve_left (fun r18 => f0x303110 h r1 r2 r13 r15 r18)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x45076 h r2 r4 r12 r13 r15)
  have r16:R 3 5:=(h.co 3 5 (by decide) (by decide)).resolve_right (fun b16 => f1x68160 h b6 b9 b11 b16)
  have b3:B 0 4:=(h.co 0 4 (by decide) (by decide)).resolve_left (fun r3 => f0x106506 h r1 r3 r13 r15 r16)
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x792 h b3 b4 b8 b9)
  rcases h.co 0 6 (by decide) (by decide) with r5|b5
  · exact t146 h r0 r1 r2 r5 r8 r12 r13 r15 r16 b3 b4 b6 b7 b9 b11 b18
  · exact t147 h r0 r1 r2 r8 r12 r13 r15 r16 b3 b4 b5 b6 b7 b9 b11 b18
theorem t144 (r0:R 0 1) (r1:R 0 2) (r12:R 2 4) (r15:R 3 4) (b7:B 1 3) (b9:B 1 5) (b11:B 2 3) : False:=by
  have r13:R 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_right (fun b13 => f1x10880 h b7 b9 b11 b13)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t145 h r0 r1 r2 r12 r13 r15 b7 b9 b11
  · exact t148 h r0 r1 r12 r13 r15 b2 b7 b9 b11
theorem t143 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b14:B 2 6) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x19584 h b7 b10 b11 b14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529411 h r0 r1 r10 r12 r19)
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x5410 h r1 r5 r8 r10 r12)
  exact f1x786480 h b4 b5 b18 b19
theorem t142 (r0:R 0 1) (r1:R 0 2) (r8:R 1 4) (r9:R 1 5) (r12:R 2 4) (r14:R 2 6) (r15:R 3 4) (b4:B 0 5) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b18:B 4 5) : False:=by
  have b5:B 0 6:=(h.co 0 6 (by decide) (by decide)).resolve_left (fun r5 => f0x20769 h r0 r5 r8 r12 r14)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x540931 h r0 r1 r8 r14 r19)
  exact f1x786480 h b4 b5 b18 b19
theorem t141 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (b7:B 1 3) (b11:B 2 3) (b16:B 3 5) (b18:B 4 5) : False:=by
  have r8:R 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_right (fun b8 => f1x328064 h b7 b8 b16 b18)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x4882 h r1 r4 r8 r9 r12)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t142 h r0 r1 r8 r9 r12 r14 r15 b4 b7 b11 b16 b18
  · exact t143 h r0 r1 r8 r9 r12 r15 b4 b7 b11 b14 b16 b18
theorem t140 (r0:R 0 1) (r1:R 0 2) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b5:B 0 6) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b18:B 4 5) : False:=by
  have r19:R 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_right (fun b19 => f1x786480 h b4 b5 b18 b19)
  have b10:B 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_left (fun r10 => f0x529411 h r0 r1 r10 r12 r19)
  have r2:R 0 3:=(h.co 0 3 (by decide) (by decide)).resolve_right (fun b2 => f1x1188 h b2 b5 b7 b10)
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x659462 h r1 r2 r12 r17 r19)
  exact f1x134208 h b6 b10 b11 b17
theorem t139 (r0:R 0 1) (r1:R 0 2) (r5:R 0 6) (r9:R 1 5) (r12:R 2 4) (r15:R 3 4) (r16:R 3 5) (b3:B 0 4) (b4:B 0 5) (b6:B 1 2) (b7:B 1 3) (b11:B 2 3) (b18:B 4 5) : False:=by
  have b17:B 3 6:=(h.co 3 6 (by decide) (by decide)).resolve_left (fun r17 => f0x197153 h r0 r5 r9 r16 r17)
  have r10:R 1 6:=(h.co 1 6 (by decide) (by decide)).resolve_right (fun b10 => f1x134208 h b6 b10 b11 b17)
  have b19:B 4 6:=(h.co 4 6 (by decide) (by decide)).resolve_left (fun r19 => f0x529411 h r0 r1 r10 r12 r19)
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x5410 h r1 r5 r8 r10 r12)
  exact f1x655744 h b7 b8 b17 b19
end A5.App.FFiveStar
