import A5AppWedgeT01
namespace A5.App.FWedge
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem t2 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (r10:R 2 4) (b0:B 0 1) (b1:B 0 2) : False:=by
  have b12:B 3 4:=(h.co 3 4 (by decide)).resolve_left (fun r12 => f0x5187 h r0 r1 r6 r10 r12)
  rcases h.co 1 4 (by decide) with r7|b7
  · exact t3 h r0 r1 r6 r7 r10 b0 b1 b12
  · exact t6 h r0 r1 r6 r10 b0 b1 b7 b12
theorem t1 (r0:R 0 1) (r1:R 0 2) (r6:R 1 3) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 2 4 (by decide) with r10|b10
  · exact t2 h r0 r1 r6 r10 b0 b1
  · exact t9 h r0 r1 r6 b0 b1 b10
theorem t0 (r0:R 0 1) (r1:R 0 2) (b0:B 0 1) (b1:B 0 2) : False:=by
  rcases h.co 1 3 (by decide) with r6|b6
  · exact t1 h r0 r1 r6 b0 b1
  · exact t16 h r0 r1 b0 b1 b6
end A5.App.FWedge
