import A5AppFiveStarT41
namespace A5.App.FFiveStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t6 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r9:R 1 5) (r11:R 2 3) (b8:B 1 4) (b15:B 3 4) : False:=by
  have b13:B 2 5:=(h.co 2 5 (by decide) (by decide)).resolve_left (fun r13 => f0x10757 h r0 r2 r9 r11 r13)
  have b4:B 0 5:=(h.co 0 5 (by decide) (by decide)).resolve_left (fun r4 => f0x2644 h r2 r4 r6 r9 r11)
  rcases h.co 2 6 (by decide) (by decide) with r14|b14
  · exact t7 h r0 r2 r3 r6 r9 r11 r14 b4 b8 b13 b15
  · exact t8 h r0 r2 r3 r6 r9 r11 b4 b8 b13 b14 b15
theorem t5 (r0:R 0 1) (r2:R 0 3) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) (b15:B 3 4) : False:=by
  have b8:B 1 4:=(h.co 1 4 (by decide) (by decide)).resolve_left (fun r8 => f0x2380 h r2 r3 r6 r8 r11)
  rcases h.co 1 5 (by decide) (by decide) with r9|b9
  · exact t6 h r0 r2 r3 r6 r9 r11 b8 b15
  · exact t9 h r0 r2 r3 r6 r11 b8 b9 b15
theorem t4 (r0:R 0 1) (r3:R 0 4) (r6:R 1 2) (r11:R 2 3) : False:=by
  have b15:B 3 4:=(h.co 3 4 (by decide) (by decide)).resolve_left (fun r15 => f0x34889 h r0 r3 r6 r11 r15)
  rcases h.co 0 3 (by decide) (by decide) with r2|b2
  · exact t5 h r0 r2 r3 r6 r11 b15
  · exact t12 h r0 r3 r6 r11 b2 b15
theorem t3 (r0:R 0 1) (r3:R 0 4) (r11:R 2 3) : False:=by
  rcases h.co 1 2 (by decide) (by decide) with r6|b6
  · exact t4 h r0 r3 r6 r11
  · exact t23 h r0 r3 r11 b6
theorem t2 (r0:R 0 1) (r11:R 2 3) : False:=by
  rcases h.co 0 4 (by decide) (by decide) with r3|b3
  · exact t3 h r0 r3 r11
  · exact t56 h r0 r11 b3
theorem t1 (r0:R 0 1) : False:=by
  rcases h.co 2 3 (by decide) (by decide) with r11|b11
  · exact t2 h r0 r11
  · exact t133 h r0 b11
theorem t0  : False:=by
  rcases h.co 0 1 (by decide) (by decide) with r0|b0
  · exact t1 h r0
  · exact t272 h b0
end A5.App.FFiveStar
