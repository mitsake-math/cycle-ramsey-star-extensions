import A5AppTwoPairsC00
namespace A5.App.FTwoPairs
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000
variable {R B:P} (h:Bad R B)
include h
theorem f1x3096 (b3:B 0 4) (b4:B 0 5) (b10:B 2 4) (b11:B 2 5) : False:=h.nb 0 4 2 5 (by decide) b3 (h.bs _ _ b10) b11 (h.bs _ _ b4)
theorem f1x12312 (b3:B 0 4) (b4:B 0 5) (b12:B 3 4) (b13:B 3 5) : False:=h.nb 0 4 3 5 (by decide) b3 (h.bs _ _ b12) b13 (h.bs _ _ b4)
theorem f1x4768 (b5:B 1 2) (b7:B 1 4) (b9:B 2 3) (b12:B 3 4) : False:=h.nb 1 2 3 4 (by decide) b5 b9 b12 (h.bs _ _ b7)
theorem f1x8992 (b5:B 1 2) (b8:B 1 5) (b9:B 2 3) (b13:B 3 5) : False:=h.nb 1 2 3 5 (by decide) b5 b9 b13 (h.bs _ _ b8)
theorem f1x1728 (b6:B 1 3) (b7:B 1 4) (b9:B 2 3) (b10:B 2 4) : False:=h.nb 1 3 2 4 (by decide) b6 (h.bs _ _ b9) b10 (h.bs _ _ b7)
theorem f1x2880 (b6:B 1 3) (b8:B 1 5) (b9:B 2 3) (b11:B 2 5) : False:=h.nb 1 3 2 5 (by decide) b6 (h.bs _ _ b9) b11 (h.bs _ _ b8)
theorem f1x20800 (b6:B 1 3) (b8:B 1 5) (b12:B 3 4) (b14:B 4 5) : False:=h.nb 1 3 4 5 (by decide) b6 b12 b14 (h.bs _ _ b8)
theorem f1x24768 (b6:B 1 3) (b7:B 1 4) (b13:B 3 5) (b14:B 4 5) : False:=h.nb 1 3 5 4 (by decide) b6 b13 (h.bs _ _ b14) (h.bs _ _ b7)
theorem f1x3456 (b7:B 1 4) (b8:B 1 5) (b10:B 2 4) (b11:B 2 5) : False:=h.nb 1 4 2 5 (by decide) b7 (h.bs _ _ b10) b11 (h.bs _ _ b8)
theorem f1x12672 (b7:B 1 4) (b8:B 1 5) (b12:B 3 4) (b13:B 3 5) : False:=h.nb 1 4 3 5 (by decide) b7 (h.bs _ _ b12) b13 (h.bs _ _ b8)
theorem f1x15360 (b10:B 2 4) (b11:B 2 5) (b12:B 3 4) (b13:B 3 5) : False:=h.nb 2 4 3 5 (by decide) b10 (h.bs _ _ b12) b13 (h.bs _ _ b11)
end A5.App.FTwoPairs
