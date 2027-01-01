import A5AppTwoPairsT02
namespace A5.App.FTwoPairs
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t2 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r9:R 2 3) (b0:B 0 1) (b9:B 2 3) : False:=by
  rcases h.co 4 5 (by decide) with r14|b14
  · exact t3 h r0 r1 r6 r9 r14 b0 b9
  · exact t14 h r0 r1 r6 r9 b0 b9 b14
theorem t1 (r0:R 0 1) (r1:R 0 2) (r9:R 2 3) (b0:B 0 1) (b9:B 2 3) : False:=by
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t2 h r0 r1 r6 r9 b0 b9
  · exact t17 h r0 r1 r9 b0 b6 b9
theorem t0 (r0:R 0 1) (r9:R 2 3) (b0:B 0 1) (b9:B 2 3) : False:=by
  rcases h.co 0 2 (by decide) with r1|b1
  · exact t1 h r0 r1 r9 b0 b9
  · exact t28 h r0 r9 b0 b1 b9
end A5.App.FTwoPairs
