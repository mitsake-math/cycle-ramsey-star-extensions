import A5AppQuadStarT98
namespace A5.App.FQuadStar
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t2 (r4:R 0 5) (r10:R 1 6) : False:=by
  rcases h.co 2 5 (by decide) (by decide) with r13|b13
  · exact t3 h r4 r10 r13
  · exact t144 h r4 r10 b13
theorem t1 (r4:R 0 5) : False:=by
  rcases h.co 1 6 (by decide) (by decide) with r10|b10
  · exact t2 h r4 r10
  · exact t305 h r4 b10
theorem t0  : False:=by
  rcases h.co 0 5 (by decide) (by decide) with r4|b4
  · exact t1 h r4
  · exact t570 h b4
end A5.App.FQuadStar
